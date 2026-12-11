/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Geometry.ScatteringDiagram.WallSpace.Ray
public import Mei.Algebra.Lie.Graded.Ray
public import Mei.Algebra.PositiveDegrees.Ray.Basic
public import Mei.Algebra.Lie.BCH.Subgroup
public import Mei.Algebra.Lie.BCH.Completion
public import Mei.Algebra.Lie.BCH.Ray.Factor

/-!
# Completed wall groups

A wall group consists of the completed BCH elements whose logarithm at each
finite order lies in the image of a supported-ray wall Lie algebra. These are
subgroups, and wall groups with rationally proportional normals commute
elementwise, including groups belonging to different supported rays. So do wall groups on two
supported rays each of whose normals annihilates the geometric direction of the other ray.

Finite images commute with all truncation transitions. Membership retains the
actual allowed ray degrees through `TauCeti.DirectedWallSpaces.raySubmodule`. A label whose
logarithmic coefficients on a ray lie in the wall spaces of one normal has its ray factor
(`TauCeti.PositiveDegrees.rayFactor`) in the corresponding wall group.
The construction uses `LieSubalgebra.map`, `LieSubalgebra.bchSubgroupOver`, and
inverse images and intersections of subgroups from Mathlib.
-/

public section

open TauCeti (SupportedRay)

open TauCeti (DirectedWallSpaces)

namespace TauCeti.DirectedWallSpaces

open Mei

variable {Γ Λ R L : Type*} [AddCommGroup Γ] [AddCommMonoid Λ]
  [CommRing R] [LieRing L] [LieAlgebra R L] [DecidableEq Γ]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} {d : TauCeti.PositiveDegrees Γ}
  [GradedLieAlgebra ℒ] [TauCeti.IsPositiveGrading d ℒ]
  (H : DirectedWallSpaces ρ ℒ)

/-- The image of a supported-ray wall Lie algebra in a finite degree quotient. -/
def truncatedRayLieSubalgebra (w : SupportedRay d) (m : Λ →+ ℤ) (k : ℕ) :
    LieSubalgebra R (d.truncatedLie ℒ k) :=
  (H.wallRayLieSubalgebra w m).map (d.degreeIdeal ℒ k).mkQ

/-- A finite wall logarithm is represented by an element of the original ray sum. -/
@[simp]
theorem mem_truncatedRayLieSubalgebra (w : SupportedRay d) (m : Λ →+ ℤ) (k : ℕ)
    (x : d.truncatedLie ℒ k) :
    x ∈ H.truncatedRayLieSubalgebra w m k ↔
      ∃ y ∈ H.raySubmodule w m, (d.degreeIdeal ℒ k).mkQ y = x := by
  simp only [truncatedRayLieSubalgebra, LieSubalgebra.mem_map, mem_wallRayLieSubalgebra]

/-- Truncation maps a finer ray Lie algebra onto the corresponding coarser one. -/
theorem map_truncatedRayLieSubalgebra (w : SupportedRay d) (m : Λ →+ ℤ)
    {k l : ℕ} (h : k ≤ l) :
    (H.truncatedRayLieSubalgebra w m l).map (d.truncationMap ℒ h) =
      H.truncatedRayLieSubalgebra w m k := by
  ext x
  simp only [LieSubalgebra.mem_map, mem_truncatedRayLieSubalgebra]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, by simp [LieIdeal.mkQ_apply]⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(d.degreeIdeal ℒ l).mkQ z, ⟨z, hz, rfl⟩, by simp [LieIdeal.mkQ_apply]⟩

/-- A ray not meeting the cutoff has its entire wall sum in the degree ideal. -/
theorem raySubmodule_le_degreeIdeal (w : SupportedRay d) (m : Λ →+ ℤ) (k : ℕ)
    (hw : w ∉ d.raysAtOrder k) : H.raySubmodule w m ≤ (d.degreeIdeal ℒ k).toSubmodule := by
  rw [raySubmodule_def]
  refine iSup_le fun n => (H.wall_le_piece n m).trans (d.le_degreeIdeal ℒ ?_)
  by_contra hn
  exact hw ((d.mem_raysAtOrder).mpr ⟨n, n.property, le_of_not_gt hn⟩)

/-- Rays with no actual allowed degree at or below the cutoff have zero finite image. -/
theorem truncatedRayLieSubalgebra_eq_bot (w : SupportedRay d) (m : Λ →+ ℤ) (k : ℕ)
    (hw : w ∉ d.raysAtOrder k) : H.truncatedRayLieSubalgebra w m k = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (H.mem_truncatedRayLieSubalgebra w m k x).mp hx
  exact (d.degreeIdeal ℒ k).mkQ_eq_zero.mpr (H.raySubmodule_le_degreeIdeal w m k hw hy)

/-- If two ray sums commute, so do their images after finite truncation. -/
theorem lie_eq_zero_of_mem_truncatedRayLieSubalgebra_of_forall {w v : SupportedRay d}
    {m m' : Λ →+ ℤ}
    (hlie : ∀ x ∈ H.raySubmodule w m, ∀ y ∈ H.raySubmodule v m', ⁅x, y⁆ = 0)
    {k : ℕ} {x y : d.truncatedLie ℒ k}
    (hx : x ∈ H.truncatedRayLieSubalgebra w m k)
    (hy : y ∈ H.truncatedRayLieSubalgebra v m' k) : ⁅x, y⁆ = 0 := by
  obtain ⟨a, ha, hax⟩ := (H.mem_truncatedRayLieSubalgebra w m k _).mp hx
  obtain ⟨b, hb, hby⟩ := (H.mem_truncatedRayLieSubalgebra v m' k _).mp hy
  rw [← hax, ← hby, ← LieHom.map_lie, hlie a ha b hb, map_zero]

/-- Proportional normals still give zero brackets after finite truncation. -/
theorem lie_eq_zero_of_mem_truncatedRayLieSubalgebra {w v : SupportedRay d}
    {m m' : Λ →+ ℤ} {k : ℕ} {x y : d.truncatedLie ℒ k}
    (hx : x ∈ H.truncatedRayLieSubalgebra w m k)
    (hy : y ∈ H.truncatedRayLieSubalgebra v m' k)
    {c e : ℤ} (hc : c ≠ 0) (he : e ≠ 0) (hm : c • m = e • m') : ⁅x, y⁆ = 0 :=
  H.lie_eq_zero_of_mem_truncatedRayLieSubalgebra_of_forall
    (fun _ ha _ hb => H.lie_eq_zero_of_mem_raySubmodule_of_proportional ha hb hc he hm) hx hy

variable [Algebra ℚ R] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]

/-- The completed subgroup whose finite logarithms lie in the supported-ray
wall spaces. The primitive generator need not itself be an allowed degree. -/
noncomputable def wallGroup (w : SupportedRay d) (m : Λ →+ ℤ) :
    Subgroup (d.completedBCHGroup ℒ) :=
  ⨅ k, (H.truncatedRayLieSubalgebra w m k).bchSubgroupOver.comap
    (TauCeti.CompletedGroup.projection k)

/-- A completed wall label is tested by its logarithms at all finite orders. -/
@[simp]
theorem mem_wallGroup (w : SupportedRay d) (m : Λ →+ ℤ) (g : d.completedBCHGroup ℒ) :
    g ∈ H.wallGroup w m ↔ ∀ k,
      TauCeti.BCHGroup.log (L := d.truncatedLie ℒ k) (TauCeti.CompletedGroup.projection k g) ∈
        H.truncatedRayLieSubalgebra w m k := by
  simp only [wallGroup, Subgroup.mem_iInf]
  exact forall_congr' fun k => LieSubalgebra.mem_bchSubgroupOver _ _

/-- Wall labels are supported on their underlying ray, independently of the normal. -/
theorem wallGroup_le_completedRaySubgroup (w : SupportedRay d) (m : Λ →+ ℤ) :
    H.wallGroup w m ≤ d.completedRaySubgroup ℒ w := by
  intro g hg
  rw [TauCeti.PositiveDegrees.mem_completedRaySubgroup]
  intro k
  rw [← d.map_mkQ_rayLieSubalgebra ℒ w k]
  obtain ⟨x, hx, he⟩ := (H.mem_truncatedRayLieSubalgebra w m k _).mp
    ((H.mem_wallGroup w m g).mp hg k)
  exact ⟨x, H.raySubmodule_le_rayLieSubalgebra w m hx, he⟩

/-- If the wall spaces exhaust a ray Lie algebra, their completed wall group is
the entire completed ray subgroup. -/
theorem wallGroup_eq_completedRaySubgroup (w : SupportedRay d) (m : Λ →+ ℤ)
    (h : H.raySubmodule w m = (TauCeti.rayLieSubalgebra ℒ w).toSubmodule) :
    H.wallGroup w m = d.completedRaySubgroup ℒ w := by
  have he : H.wallRayLieSubalgebra w m = TauCeti.rayLieSubalgebra ℒ w := by
    ext x
    rw [H.mem_wallRayLieSubalgebra, h]
    exact LieSubalgebra.mem_toSubmodule (TauCeti.rayLieSubalgebra ℒ w)
  ext g
  simp only [H.mem_wallGroup, TauCeti.PositiveDegrees.mem_completedRaySubgroup,
    truncatedRayLieSubalgebra, he, d.map_mkQ_rayLieSubalgebra]

/-- Exponentiating an element of a supported-ray wall algebra gives a completed wall label. -/
theorem expToCompletion_mem_wallGroup {w : SupportedRay d} {m : Λ →+ ℤ} {x : L}
    (hx : x ∈ H.raySubmodule w m) : d.expToCompletion ℒ x ∈ H.wallGroup w m := by
  rw [mem_wallGroup]
  intro k
  rw [TauCeti.PositiveDegrees.projection_expToCompletion, TauCeti.BCHGroup.log_exp,
    mem_truncatedRayLieSubalgebra]
  exact ⟨x, hx, rfl⟩

/-- The ray factor of a completed label is a wall label as soon as the logarithmic
coefficients of the label in the actual degrees of the ray lie in the wall spaces. -/
theorem rayFactor_mem_wallGroup {g : d.completedBCHGroup ℒ} {w : SupportedRay d}
    {m : Λ →+ ℤ} (hg : ∀ n ∈ w.rayDegrees, (d.logComponent ℒ g n : L) ∈ H.wall n m) :
    d.rayFactor ℒ g w ∈ H.wallGroup w m := by
  classical
  rw [mem_wallGroup]
  intro k
  rw [d.log_projection_rayFactor ℒ g w k, mem_truncatedRayLieSubalgebra]
  refine ⟨_, Submodule.sum_mem _ fun n _ => ?_, rfl⟩
  split_ifs with hn
  · exact H.wall_le_raySubmodule w m hn (hg n hn)
  · exact zero_mem _

/-- A finite wall logarithm has no homogeneous component off its actual supported ray.
The primitive generator need not itself belong to the positive monoid. -/
theorem decompose_log_projection_eq_zero_of_notMem_rayDegrees
    {w : SupportedRay d} {m : Λ →+ ℤ} {g : d.completedBCHGroup ℒ}
    (hg : g ∈ H.wallGroup w m) (k : ℕ) {n : Γ} (hn : n ∉ w.rayDegrees) :
    (DirectSum.decompose (d.truncatedGrading ℒ k)
      (TauCeti.BCHGroup.log (TauCeti.CompletedGroup.projection k g)) n : d.truncatedLie ℒ k) =
    0 := by
  obtain ⟨y, hy, he⟩ := (H.mem_truncatedRayLieSubalgebra w m k _).mp
    ((H.mem_wallGroup w m g).mp hg k)
  rw [← he, LieIdeal.mkQ_apply, d.decompose_truncatedGrading_mk,
    H.decompose_eq_zero_of_notMem_rayDegrees hy hn]
  exact Submodule.Quotient.mk_zero _

/-- A completed wall label is invisible below the first actual degree on its ray. -/
theorem projection_eq_one_of_notMem_raysAtOrder {w : SupportedRay d} {m : Λ →+ ℤ}
    {g : d.completedBCHGroup ℒ} (hg : g ∈ H.wallGroup w m) (k : ℕ)
    (hw : w ∉ d.raysAtOrder k) : TauCeti.CompletedGroup.projection k g = 1 := by
  apply (TauCeti.BCHGroup.log (L := d.truncatedLie ℒ k)).injective
  have h := (H.mem_wallGroup w m g).mp hg k
  rw [H.truncatedRayLieSubalgebra_eq_bot w m k hw, LieSubalgebra.mem_bot] at h
  exact h.trans TauCeti.BCHGroup.log_one.symm

/-- A vanishing ray wall space has no nonidentity completed wall labels. -/
theorem wallGroup_eq_bot_of_raySubmodule_eq_bot (w : SupportedRay d) (m : Λ →+ ℤ)
    (h : H.raySubmodule w m = ⊥) : H.wallGroup w m = ⊥ := by
  apply le_antisymm _ bot_le
  intro g hg
  apply TauCeti.CompletedGroup.ext
  intro k
  rw [map_one]
  apply (TauCeti.BCHGroup.log (L := d.truncatedLie ℒ k)).injective
  obtain ⟨y, hy, heq⟩ := (H.mem_truncatedRayLieSubalgebra w m k _).mp
    ((H.mem_wallGroup w m g).mp hg k)
  rw [h, Submodule.mem_bot] at hy
  subst y
  exact ((map_zero (d.degreeIdeal ℒ k).mkQ).symm.trans heq).symm.trans
    (TauCeti.BCHGroup.log_one (L := d.truncatedLie ℒ k)).symm

/-- A normal that does not annihilate the geometric direction of a supported ray has
trivial wall group on that ray. -/
@[simp]
theorem wallGroup_eq_bot_of_normal_ne_zero {w : SupportedRay d} {m : Λ →+ ℤ}
    (hm : m (ρ w.generator) ≠ 0) : H.wallGroup w m = ⊥ := by
  apply H.wallGroup_eq_bot_of_raySubmodule_eq_bot
  rw [raySubmodule_def]
  refine iSup_eq_bot.mpr fun n => H.nontangent _ m ?_
  obtain ⟨a, ha, hna⟩ := (SupportedRay.mem_rayDegrees.mp n.property).2
  have h := map_zsmul (m.comp ρ) a w.generator
  simp only [AddMonoidHom.comp_apply, smul_eq_mul] at h
  rw [hna, h]
  exact mul_ne_zero ha.ne' hm

/-- A nonidentity wall label requires a nonzero homogeneous wall space at some
actual allowed degree on its supported ray. -/
theorem exists_mem_wall_ne_zero_of_mem_wallGroup {w : SupportedRay d} {m : Λ →+ ℤ}
    {g : d.completedBCHGroup ℒ} (hg : g ∈ H.wallGroup w m) (hne : g ≠ 1) :
    ∃ n ∈ w.rayDegrees, ∃ x ∈ H.wall n m, x ≠ 0 := by
  by_contra! hzero
  have hr : H.raySubmodule w m = ⊥ := by
    rw [raySubmodule_def]
    refine iSup_eq_bot.mpr fun n => eq_bot_iff.mpr fun x hx => ?_
    exact (Submodule.mem_bot R).mpr (hzero n n.property x hx)
  rw [H.wallGroup_eq_bot_of_raySubmodule_eq_bot w m hr, Subgroup.mem_bot] at hg
  exact hne hg

/-- Only the identity completed label has zero normal. -/
@[simp]
theorem wallGroup_zero (w : SupportedRay d) : H.wallGroup w 0 = ⊥ :=
  H.wallGroup_eq_bot_of_raySubmodule_eq_bot w 0 (H.raySubmodule_zero w)

/-- Nonzero integer rescaling of the normal preserves the completed wall group. -/
@[simp]
theorem wallGroup_rescale (w : SupportedRay d) (m : Λ →+ ℤ)
    (c : ℤ) (hc : c ≠ 0) : H.wallGroup w (c • m) = H.wallGroup w m := by
  ext g
  simp only [mem_wallGroup, mem_truncatedRayLieSubalgebra, H.raySubmodule_rescale w m c hc]

/-- Completed labels in the wall groups of `(w, m)` and `(v, m')` commute as soon as the ray
sums of these two wall spaces commute. -/
theorem commute_of_mem_wallGroup_of_forall {w v : SupportedRay d} {m m' : Λ →+ ℤ}
    (hlie : ∀ x ∈ H.raySubmodule w m, ∀ y ∈ H.raySubmodule v m', ⁅x, y⁆ = 0)
    {g h : d.completedBCHGroup ℒ} (hg : g ∈ H.wallGroup w m) (hh : h ∈ H.wallGroup v m') :
    Commute g h := by
  apply TauCeti.CompletedGroup.ext
  intro k
  rw [map_mul, map_mul]
  have hc := TauCeti.BCHGroup.commute_exp_of_lie_eq_zero
    (H.lie_eq_zero_of_mem_truncatedRayLieSubalgebra_of_forall hlie
      ((H.mem_wallGroup w m g).mp hg k) ((H.mem_wallGroup v m' h).mp hh k))
  rw [TauCeti.BCHGroup.exp_log (L := d.truncatedLie ℒ k) (TauCeti.CompletedGroup.projection k g),
    TauCeti.BCHGroup.exp_log (L := d.truncatedLie ℒ k)
      (TauCeti.CompletedGroup.projection k h)] at hc
  exact hc.eq

/-- Completed labels with proportional normals commute, with no restriction on
their supported rays or the geometric images of those rays. -/
theorem commute_of_mem_wallGroup {w v : SupportedRay d} {m m' : Λ →+ ℤ}
    {g h : d.completedBCHGroup ℒ} (hg : g ∈ H.wallGroup w m) (hh : h ∈ H.wallGroup v m')
    {c e : ℤ} (hc : c ≠ 0) (he : e ≠ 0) (hm : c • m = e • m') : Commute g h :=
  H.commute_of_mem_wallGroup_of_forall
    (fun _ hx _ hy => H.lie_eq_zero_of_mem_raySubmodule_of_proportional hx hy hc he hm) hg hh

/-- Completed labels in the wall groups of `(w, m)` and `(v, m')` commute if `m` annihilates the
geometric direction `ρ(v)` of the generator of `v` and `m'` annihilates `ρ(w)`. The normals need
not be proportional. -/
theorem commute_of_mem_wallGroup_of_apply_eq_zero {w v : SupportedRay d} {m m' : Λ →+ ℤ}
    (hm : m (ρ v.generator) = 0) (hm' : m' (ρ w.generator) = 0)
    {g h : d.completedBCHGroup ℒ} (hg : g ∈ H.wallGroup w m) (hh : h ∈ H.wallGroup v m') :
    Commute g h :=
  H.commute_of_mem_wallGroup_of_forall
    (fun _ hx _ hy => H.lie_eq_zero_of_mem_raySubmodule_of_apply_eq_zero hm hm' hx hy) hg hh

/-- Every completed wall group is abelian. -/
noncomputable instance wallGroup_isMulCommutative (w : SupportedRay d) (m : Λ →+ ℤ) :
    IsMulCommutative (H.wallGroup w m) :=
  IsMulCommutative.of_setLike_mul_comm fun _ hg _ hh =>
    (H.commute_of_mem_wallGroup hg hh one_ne_zero one_ne_zero rfl).eq

end TauCeti.DirectedWallSpaces
