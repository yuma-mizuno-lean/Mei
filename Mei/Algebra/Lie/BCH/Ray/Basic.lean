/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.Lie.Graded.Ray.Completion
public import TauCeti.Algebra.Lie.Graded.CompletedBCHGroup.RestrictScalars
public import Mei.Algebra.Lie.Graded.Ray
public import Mei.Algebra.Lie.BCH.Subgroup
public import Mei.Algebra.Lie.BCH.Completion
public import Mei.Algebra.Lie.BCH.HomogeneousFactor

/-!
# Completed supported-ray subgroups

The completed ray subgroup consists of compatible BCH labels whose finite
logarithms are supported on one primitive ray. Finite quotient maps carry ray
algebras and their BCH subgroups onto the corresponding lower-order objects.
A completed label lies on a ray exactly when its logarithmic coefficients vanish off the
actual ray degrees. Distinct ray subgroups have trivial intersection. A nonidentity
completed label whose nonidentity projections lie on rays belongs to one unique
completed ray subgroup, even if those finite rays were chosen independently. Under
`TauCeti.IsAbelianRays`, labels in one completed ray subgroup commute, so coincident supports
can be merged
without choosing an order, including labels indexed by different nonprimitive
multiples of the same ray. Such a label then splits at every order into the
unordered product of its homogeneous factors, which are trivial off the actual ray
degrees and are themselves completed ray labels.

The construction uses `TauCeti.rayLieSubalgebra`, Mathlib's subgroup intersections
and inverse images, and `LieSubalgebra.bchSubgroupOver`. Commutation follows from
`TauCeti.BCHGroup.commute_exp_of_lie_eq_zero` at every finite order. The levelwise
subgroup, support-bound and commutation arguments follow
`Mei.Geometry.ScatteringDiagram.WallSpace.Group`, replacing wall spaces with
all homogeneous pieces on the ray. The splitting specializes
`TauCeti.PositiveDegrees.projection_eq_noncommProd_homogeneousFactor`.
-/

public section

open TauCeti (PositiveDegrees IsPositiveGrading SupportedRay)

noncomputable section

namespace TauCeti.PositiveDegrees

open Mei

section Nilpotent

variable {N R L : Type*} [AddCommGroup N] [CommRing R]
  [LieRing L] [LieAlgebra R L] [DecidableEq N]
  (d : PositiveDegrees N) (ℒ : N → Submodule R L)
  [SetLike.GradedBracket ℒ ℒ] [DirectSum.Decomposition ℒ]
  [Algebra ℚ R] [LieAlgebra ℚ L] [IsScalarTower ℚ R L] [LieRing.IsNilpotent L]

/-- A nonidentity BCH label belongs to at most one supported-ray subgroup. -/
theorem eq_of_mem_bchSubgroup_rayLieSubalgebra [HasUniqueDiv N]
    {v w : SupportedRay d} {g : TauCeti.BCHGroup L} (hg : g ≠ 1)
    (hv : g ∈ (rayLieSubalgebra ℒ v).bchSubgroupOver)
    (hw : g ∈ (rayLieSubalgebra ℒ w).bchSubgroupOver) : v = w := by
  by_contra hne
  have hz := (disjoint_rayLieSubalgebra ℒ hne).le_bot
    ⟨(LieSubalgebra.mem_bchSubgroupOver _ _).mp hv,
      (LieSubalgebra.mem_bchSubgroupOver _ _).mp hw⟩
  exact hg (TauCeti.BCHGroup.log.injective (hz.trans TauCeti.BCHGroup.log_one.symm))

end Nilpotent

variable {N R L : Type*} [AddCommGroup N] [CommRing R]
  [LieRing L] [LieAlgebra R L] [DecidableEq N]
  (d : PositiveDegrees N) (ℒ : N → Submodule R L)
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]

variable [Algebra ℚ R] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]

/-- Finite ray BCH subgroups map onto the corresponding lower-order subgroup. -/
theorem map_bchSubgroup_rayLieSubalgebra (w : SupportedRay d)
    {k l : ℕ} (h : k ≤ l) :
    (rayLieSubalgebra (d.truncatedGrading ℒ l) w).bchSubgroupOver.map
        (d.truncationMap ℒ h).bchGroupMap =
      (rayLieSubalgebra (d.truncatedGrading ℒ k) w).bchSubgroupOver := by
  rw [← LieSubalgebra.bchSubgroup_map, map_truncationMap_rayLieSubalgebra]

local notation "ℒ₀" => (fun n => Submodule.restrictScalars ℚ (ℒ n))
local notation "E" => MulEquiv.symm (d.completedBCHRestrictScalarsEquiv (R := ℚ) ℒ)

/-- Pull the rational supported-ray group back to labels over the original ring. -/
def completedRayGroupOver (w : SupportedRay d) : Subgroup (d.completedBCHGroup ℒ) :=
  (d.completedRaySubgroup ℒ₀ w).comap (E).toMonoidHom

/-- Scalar restriction detects membership of a completed label. -/
theorem mem_completedRayGroupOver_iff (w : SupportedRay d) (g : d.completedBCHGroup ℒ) :
    g ∈ d.completedRayGroupOver ℒ w ↔ (E) g ∈ d.completedRaySubgroup ℒ₀ w :=
  Iff.rfl

/-- Ray subgroup membership is detected by the support of every finite logarithm. -/
@[simp]
theorem mem_completedRayGroupOver (w : SupportedRay d) (g : d.completedBCHGroup ℒ) :
    g ∈ d.completedRayGroupOver ℒ w ↔ ∀ k,
      TauCeti.BCHGroup.log (L := d.truncatedLie ℒ k) (TauCeti.CompletedGroup.projection k g) ∈
        rayLieSubalgebra (d.truncatedGrading ℒ k) w := by
  rw [mem_completedRayGroupOver_iff, mem_completedRaySubgroup_iff]
  refine forall_congr' fun k => ?_
  erw [projection_completedBCHRestrictScalarsEquiv_symm,
    d.log_truncatedBCHRestrictScalarsEquiv_symm (R := ℚ) ℒ k]
  rw [mem_rayLieSubalgebra_iff, mem_rayLieSubalgebra_iff]
  refine forall_congr' fun n => forall_congr' fun _ => ?_
  let e := d.truncatedRestrictScalarsEquiv (R := ℚ) ℒ k
  let x := TauCeti.BCHGroup.log (L := d.truncatedLie ℒ k) (TauCeti.CompletedGroup.projection k g)
  have he := d.truncatedRestrictScalarsEquiv_decompose (R := ℚ) ℒ k n (e.symm x)
  rw [LieEquiv.apply_symm_apply] at he
  exact ⟨fun hz => he.symm.trans ((congrArg e hz).trans (map_zero e)),
    fun hz => e.injective (he.trans (hz.trans (map_zero e).symm))⟩

/-- A ray with zero Lie algebra has no nonidentity completed labels. -/
theorem completedRayGroupOver_eq_bot_of_rayLieSubalgebra_eq_bot (w : SupportedRay d)
    (hw : rayLieSubalgebra ℒ w = ⊥) : d.completedRayGroupOver ℒ w = ⊥ := by
  apply le_antisymm _ bot_le
  intro g hg
  rw [Subgroup.mem_bot]
  apply TauCeti.CompletedGroup.ext
  intro k
  apply (TauCeti.BCHGroup.log (L := d.truncatedLie ℒ k)).injective
  have hm := (d.mem_completedRayGroupOver ℒ w g).mp hg k
  rw [← map_mkQ_rayLieSubalgebra, hw] at hm
  obtain ⟨x, hx, he⟩ := (LieSubalgebra.mem_map _ _ _).mp hm
  rw [LieSubalgebra.mem_bot] at hx
  subst x
  rw [map_one]
  exact he.symm.trans (((d.degreeIdeal ℒ k).mkQ.map_zero).trans
    (TauCeti.BCHGroup.log_one (L := d.truncatedLie ℒ k)).symm)

/-- Exponentials of elements of the original ray Lie algebra lie in its completed subgroup. -/
theorem expToCompletion_mem_completedRayGroupOver {w : SupportedRay d} {x : L}
    (hx : x ∈ rayLieSubalgebra ℒ w) :
    d.expToCompletion ℒ x ∈ d.completedRayGroupOver ℒ w := by
  rw [mem_completedRayGroupOver]
  intro k
  rw [projection_expToCompletion, TauCeti.BCHGroup.log_exp, ← map_mkQ_rayLieSubalgebra]
  exact ⟨x, hx, rfl⟩

/-- Every finite ray label lifts to a completed label on the same ray. -/
theorem exists_completedRayGroupOver_projection_eq (w : SupportedRay d) (k : ℕ)
    {g : d.truncatedGroup ℒ k}
    (hg : g ∈ (rayLieSubalgebra (d.truncatedGrading ℒ k) w).bchSubgroupOver) :
    ∃ G ∈ d.completedRayGroupOver ℒ w, TauCeti.CompletedGroup.projection k G = g := by
  rw [LieSubalgebra.mem_bchSubgroupOver, ← d.map_mkQ_rayLieSubalgebra ℒ w k] at hg
  obtain ⟨x, hx, he⟩ := (LieSubalgebra.mem_map _ _ _).mp hg
  refine ⟨d.expToCompletion ℒ x, d.expToCompletion_mem_completedRayGroupOver ℒ hx, ?_⟩
  rw [projection_expToCompletion, he, TauCeti.BCHGroup.exp_log]

/-- Distinct primitive rays have no common nonidentity completed label. -/
theorem disjoint_completedRayGroupOver [HasUniqueDiv N] {v w : SupportedRay d} (h : v ≠ w) :
    Disjoint (d.completedRayGroupOver ℒ v) (d.completedRayGroupOver ℒ w) := by
  rw [disjoint_iff_inf_le]
  intro g hg
  apply (E).injective
  rw [map_one]
  exact (d.disjoint_completedRaySubgroup ℒ₀ h).le_bot ⟨hg.1, hg.2⟩

/-- If every nonidentity finite projection lies on some supported ray, a nonidentity
completed label lies on one unique supported ray. The ray may initially depend on
the cutoff; compatibility forces it to stabilize as soon as a projection is nontrivial. -/
theorem existsUnique_mem_completedRayGroupOver [HasUniqueDiv N]
    {g : d.completedBCHGroup ℒ} (hg : g ≠ 1)
    (h : ∀ k, TauCeti.CompletedGroup.projection k g ≠ 1 →
      ∃ w : SupportedRay d,
        TauCeti.CompletedGroup.projection k g ∈
          (rayLieSubalgebra (d.truncatedGrading ℒ k) w).bchSubgroupOver) :
    ∃! w : SupportedRay d, g ∈ d.completedRayGroupOver ℒ w := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, TauCeti.CompletedGroup.projection k g ≠ 1 := by
    by_contra! he
    exact hg (TauCeti.CompletedGroup.ext (fun k => (he k).trans (map_one _).symm))
  obtain ⟨w, hw⟩ := h k hk
  have hproj {a b : ℕ} (hab : a ≤ b) :
      (d.truncationMap ℒ hab).bchGroupMap (TauCeti.CompletedGroup.projection b g) =
        TauCeti.CompletedGroup.projection a g := d.bchGroupMap_projection ℒ hab g
  -- At every higher order the ray is forced by its nonidentity image at order `k`.
  have hhigh (l : ℕ) (hkl : k ≤ l) :
      TauCeti.CompletedGroup.projection l g ∈
        (rayLieSubalgebra (d.truncatedGrading ℒ l) w).bchSubgroupOver := by
    have hl : TauCeti.CompletedGroup.projection l g ≠ 1 := by
      intro he
      apply hk
      rw [← hproj hkl, he]
      exact map_one (d.truncationMap ℒ hkl).bchGroupMap
    obtain ⟨v, hv⟩ := h l hl
    have hvk : TauCeti.CompletedGroup.projection k g ∈
        (rayLieSubalgebra (d.truncatedGrading ℒ k) v).bchSubgroupOver := by
      rw [← d.map_bchSubgroup_rayLieSubalgebra ℒ v hkl]
      exact ⟨_, hv, hproj hkl⟩
    have hvw : v = w :=
      d.eq_of_mem_bchSubgroup_rayLieSubalgebra (d.truncatedGrading ℒ k) hk hvk hw
    exact hvw ▸ hv
  have hmem : g ∈ d.completedRayGroupOver ℒ w := by
    rw [mem_completedRayGroupOver]
    intro l
    by_cases hkl : k ≤ l
    · exact (LieSubalgebra.mem_bchSubgroupOver _ _).mp (hhigh l hkl)
    · have hlk : l ≤ k := by omega
      have hl : TauCeti.CompletedGroup.projection l g ∈
          (rayLieSubalgebra (d.truncatedGrading ℒ l) w).bchSubgroupOver := by
        rw [← d.map_bchSubgroup_rayLieSubalgebra ℒ w hlk]
        exact ⟨_, hw, hproj hlk⟩
      exact (LieSubalgebra.mem_bchSubgroupOver _ _).mp hl
  refine ⟨w, hmem, fun v hv => ?_⟩
  by_contra hne
  exact hg ((d.disjoint_completedRayGroupOver ℒ hne).le_bot ⟨hv, hmem⟩)

/-- A ray with no actual degree at or below the cutoff has trivial projection there. -/
theorem projection_eq_one_of_notMem_raysAtOrder {w : SupportedRay d}
    {g : d.completedBCHGroup ℒ} (hg : g ∈ d.completedRayGroupOver ℒ w) (k : ℕ)
    (hw : w ∉ d.raysAtOrder k) : TauCeti.CompletedGroup.projection k g = 1 := by
  have hle : rayLieSubalgebra ℒ w ≤ (d.degreeIdeal ℒ k).toLieSubalgebra := by
    apply (rayLieSubalgebra_le_iff ℒ w _).mpr
    intro n hn
    apply d.le_degreeIdeal ℒ
    exact lt_of_not_ge fun hnk => hw (d.mem_raysAtOrder.mpr ⟨n, hn, hnk⟩)
  obtain ⟨x, hx, he⟩ := (LieSubalgebra.mem_map _ _ _).mp
    ((d.map_mkQ_rayLieSubalgebra ℒ w k).symm ▸
      (d.mem_completedRayGroupOver ℒ w g).mp hg k)
  apply (TauCeti.BCHGroup.log (L := d.truncatedLie ℒ k)).injective
  exact (he.symm.trans ((d.degreeIdeal ℒ k).mkQ_eq_zero.mpr (hle hx))).trans
    (TauCeti.BCHGroup.log_one (L := d.truncatedLie ℒ k)).symm

/-- A choice of one completed label on each supported ray is finite at every order. -/
theorem hasFiniteSupport_completedRayGroupOver [HasUniqueDiv N]
    (g : ∀ w : SupportedRay d, d.completedRayGroupOver ℒ w) :
    TauCeti.CompletedGroup.HasFiniteSupport (fun w => (g w : d.completedBCHGroup ℒ)) := by
  intro k
  apply (d.finite_raysAtOrder k).subset
  intro w hw
  by_contra hn
  exact hw (d.projection_eq_one_of_notMem_raysAtOrder ℒ (g w).property k hn)

/-- Labels on one supported ray commute whenever the ray Lie algebras are abelian. -/
theorem commute_of_mem_completedRayGroupOver [TauCeti.IsAbelianRays d ℒ]
    {w : SupportedRay d} {g h : d.completedBCHGroup ℒ}
    (hg : g ∈ d.completedRayGroupOver ℒ w) (hh : h ∈ d.completedRayGroupOver ℒ w) :
    Commute g h := by
  apply (E).injective
  rw [map_mul, map_mul]
  exact (d.commute_of_mem_completedRaySubgroup ℒ₀ (w := w)
    ((d.mem_completedRayGroupOver_iff ℒ w g).mp hg)
    ((d.mem_completedRayGroupOver_iff ℒ w h).mp hh)).eq

/-- Abelian rays give abelian completed ray subgroups. -/
instance completedRayGroupOver_isMulCommutative [TauCeti.IsAbelianRays d ℒ] (w : SupportedRay d) :
    IsMulCommutative (d.completedRayGroupOver ℒ w) :=
  IsMulCommutative.of_setLike_mul_comm fun _ hg _ hh =>
    (d.commute_of_mem_completedRayGroupOver ℒ hg hh).eq

/-- A completed ray label has no logarithmic coefficient off the actual ray degrees. -/
theorem logComponent_eq_zero_of_notMem_rayDegrees {w : SupportedRay d}
    {g : d.completedBCHGroup ℒ} (hg : g ∈ d.completedRayGroupOver ℒ w) {n : N}
    (hn : n ∉ w.rayDegrees) : d.logComponent ℒ g n = 0 := by
  let k := (d.degree n).toNat
  obtain ⟨x, hx, he⟩ := (LieSubalgebra.mem_map _ _ _).mp
    ((d.map_mkQ_rayLieSubalgebra ℒ w k).symm ▸
      (d.mem_completedRayGroupOver ℒ w g).mp hg k)
  rw [d.logComponent_eq_decompose ℒ g (Int.self_le_toNat _) he]
  exact Subtype.ext ((mem_rayLieSubalgebra_iff ℒ w x).mp hx n hn)

/-- Every logarithmic coefficient of a completed ray label lies in the ray Lie algebra. -/
theorem logComponent_mem_rayLieSubalgebra {w : SupportedRay d}
    {g : d.completedBCHGroup ℒ} (hg : g ∈ d.completedRayGroupOver ℒ w) (n : N) :
    (d.logComponent ℒ g n : L) ∈ rayLieSubalgebra ℒ w := by
  by_cases hn : n ∈ w.rayDegrees
  · exact le_rayLieSubalgebra ℒ hn (d.logComponent ℒ g n).property
  · rw [d.logComponent_eq_zero_of_notMem_rayDegrees ℒ hg hn, ZeroMemClass.coe_zero]
    exact zero_mem _

/-- A completed label lies on a supported ray exactly when its logarithmic coefficients
vanish off the actual ray degrees. -/
theorem mem_completedRayGroupOver_iff_logComponent (w : SupportedRay d)
    (g : d.completedBCHGroup ℒ) :
    g ∈ d.completedRayGroupOver ℒ w ↔ ∀ n, n ∉ w.rayDegrees → d.logComponent ℒ g n = 0 := by
  refine ⟨fun hg _ hn => d.logComponent_eq_zero_of_notMem_rayDegrees ℒ hg hn, fun h => ?_⟩
  rw [mem_completedRayGroupOver]
  intro k
  rw [log_projection_eq_mkQ_sum, ← d.map_mkQ_rayLieSubalgebra ℒ w k]
  refine (LieSubalgebra.mem_map _ _ _).mpr ⟨_, Submodule.sum_mem (rayLieSubalgebra ℒ w).toSubmodule
    fun n _ => ?_, rfl⟩
  by_cases hn : n ∈ w.rayDegrees
  · exact le_rayLieSubalgebra ℒ hn (d.logComponent ℒ g n).property
  · rw [h n hn, ZeroMemClass.coe_zero]
    exact zero_mem _

/-- The homogeneous factors of a completed ray label are completed ray labels. -/
theorem homogeneousFactor_mem_completedRayGroupOver {w : SupportedRay d}
    {g : d.completedBCHGroup ℒ} (hg : g ∈ d.completedRayGroupOver ℒ w) (n : N) :
    d.homogeneousFactor ℒ g n ∈ d.completedRayGroupOver ℒ w := by
  rw [homogeneousFactor_def]
  exact d.expToCompletion_mem_completedRayGroupOver ℒ (d.logComponent_mem_rayLieSubalgebra ℒ hg n)

/-- Off the actual ray degrees, the homogeneous factors of a ray label are trivial. -/
theorem homogeneousFactor_eq_one_of_notMem_rayDegrees {w : SupportedRay d}
    {g : d.completedBCHGroup ℒ} (hg : g ∈ d.completedRayGroupOver ℒ w) {n : N}
    (hn : n ∉ w.rayDegrees) : d.homogeneousFactor ℒ g n = 1 := by
  rw [homogeneousFactor_def, d.logComponent_eq_zero_of_notMem_rayDegrees ℒ hg hn,
    ZeroMemClass.coe_zero, expToCompletion_zero]

/-- A completed label on an abelian ray splits into its actual homogeneous degrees: at
every order it is the unordered product of its homogeneous factors, over any finite set
containing the ray degrees retained at that order. -/
theorem projection_eq_noncommProd_homogeneousFactor_of_mem_completedRayGroupOver
    [TauCeti.IsAbelianRays d ℒ] {w : SupportedRay d} {g : d.completedBCHGroup ℒ}
    (hg : g ∈ d.completedRayGroupOver ℒ w) (k : ℕ) (s : Finset N)
    (hs : ∀ n ∈ w.rayDegrees, d.degree n ≤ k → n ∈ s) :
    TauCeti.CompletedGroup.projection k g =
      s.noncommProd (fun n => TauCeti.CompletedGroup.projection k (d.homogeneousFactor ℒ g n))
        (fun n _ m _ _ => (d.commute_homogeneousFactor ℒ (lie_eq_zero_of_mem_rayLieSubalgebra ℒ
          (d.logComponent_mem_rayLieSubalgebra ℒ hg n)
          (d.logComponent_mem_rayLieSubalgebra ℒ hg m))).map _) :=
  d.projection_eq_noncommProd_homogeneousFactor (fun n m =>
    lie_eq_zero_of_mem_rayLieSubalgebra ℒ (d.logComponent_mem_rayLieSubalgebra ℒ hg n)
      (d.logComponent_mem_rayLieSubalgebra ℒ hg m)) k s fun n hk h0 =>
    hs n (by_contra fun hn => h0 (d.logComponent_eq_zero_of_notMem_rayDegrees ℒ hg hn)) hk

end TauCeti.PositiveDegrees
