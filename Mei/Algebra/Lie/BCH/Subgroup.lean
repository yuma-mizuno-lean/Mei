/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mei.Algebra.Lie.BCH.Group
public import Mei.Algebra.Lie.Nilpotent
public import Mei.Algebra.Lie.RestrictScalars
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# BCH subgroups and quotients

A Lie subalgebra of a nilpotent Lie algebra over a commutative rational algebra
exponentiates to a subgroup. This subgroup is characterized by membership of the
logarithm, and is naturally isomorphic to the subalgebra's own BCH group. Images
and inverse images agree with those of Lie subalgebras.

Modulo any submodule containing all brackets of the subalgebra, BCH is addition, so
the logarithm of a product in the subgroup is the sum of the logarithms of its
factors. This passes to the abelian quotient of the subalgebra, where BCH is
addition by `TauCeti.bch_eq_add_of_lie_eq_zero`.

For a Lie ideal the subgroup is normal: it is the kernel of the group map induced
by the Lie quotient. The corresponding group quotient is the BCH group of the
Lie quotient. The comparison is obtained from the rational comparison by restricting scalars.
-/

public section

noncomputable section

open TauCeti.BCHGroup

variable {R L L' : Type*} [CommRing R] [Algebra ℚ R]
  [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [LieRing.IsNilpotent L]
  [LieRing L'] [LieAlgebra R L'] [LieAlgebra ℚ L'] [IsScalarTower ℚ R L']
  [LieRing.IsNilpotent L']

namespace LieSubalgebra

/-- Lie subalgebras are closed under the BCH operation. -/
theorem bch_mem (K : LieSubalgebra R L) {x y : L} (hx : x ∈ K) (hy : y ∈ K) :
    TauCeti.bch x y ∈ K := by
  rw [← K.mem_restrictScalars ℚ]
  exact TauCeti.bch_mem ((K.mem_restrictScalars ℚ).mpr hx) ((K.mem_restrictScalars ℚ).mpr hy)

/-- Modulo any submodule containing all brackets of a Lie subalgebra, BCH on that subalgebra
is addition. -/
theorem bch_sub_add_mem (K : LieSubalgebra R L) (J : Submodule R L)
    (hJ : ∀ x ∈ K, ∀ y ∈ K, ⁅x, y⁆ ∈ J) {x y : L} (hx : x ∈ K) (hy : y ∈ K) :
    TauCeti.bch x y - (x + y) ∈ J := by
  let I : LieIdeal ℚ K :=
    { carrier := {z | (z : L) ∈ J}
      add_mem' := J.add_mem
      zero_mem' := J.zero_mem
      smul_mem' := fun q _ hz => J.smul_of_tower_mem q hz
      lie_mem := fun {a z} _ => hJ a a.property z z.property }
  have : IsLieAbelian (K ⧸ I) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨a, rfl⟩ := I.surjective_mkQ a
    obtain ⟨b, rfl⟩ := I.surjective_mkQ b
    rw [← LieHom.map_lie, LieIdeal.mkQ_eq_zero]
    exact hJ a a.property b b.property
  let x' : K := ⟨x, hx⟩
  let y' : K := ⟨y, hy⟩
  have hbch : ((TauCeti.bch x' y' : K) : L) = TauCeti.bch x y := by
    simpa only [LieHom.restrictScalars_apply, LieSubalgebra.coe_incl] using
      (K.incl.restrictScalars ℚ).map_bch x' y'
  have hI : TauCeti.bch x' y' - (x' + y') ∈ I := by
    rw [← LieIdeal.mkQ_eq_zero, map_sub, LieHom.map_bch,
      TauCeti.bch_eq_add_of_lie_eq_zero (this.trivial _ _), map_add, sub_self]
  -- Membership in `I` is membership of the underlying element of `L` in `J`.
  have hJ' : ((TauCeti.bch x' y' - (x' + y') : K) : L) ∈ J := hI
  rwa [AddSubgroupClass.coe_sub, AddMemClass.coe_add, hbch] at hJ'

/-- The subgroup consisting of exponentials of elements of a Lie subalgebra. -/
def bchSubgroupOver (K : LieSubalgebra R L) : Subgroup (TauCeti.BCHGroup L) :=
  (K.restrictScalars ℚ).bchSubgroup

/-- Membership in the exponential subgroup is tested by logarithm. -/
@[simp]
theorem mem_bchSubgroupOver (K : LieSubalgebra R L) (g : TauCeti.BCHGroup L) :
    g ∈ K.bchSubgroupOver ↔ log g ∈ K := by
  rw [bchSubgroupOver, mem_bchSubgroup, mem_restrictScalars]

/-- Modulo any submodule containing all brackets of a Lie subalgebra, the logarithm of a
product in its exponential subgroup is the sum of the logarithms of the factors. -/
theorem log_list_prod_sub_sum_mem (K : LieSubalgebra R L) (J : Submodule R L)
    (hJ : ∀ x ∈ K, ∀ y ∈ K, ⁅x, y⁆ ∈ J) {l : List (TauCeti.BCHGroup L)}
    (hl : ∀ g ∈ l, g ∈ K.bchSubgroupOver) : log l.prod - (l.map log).sum ∈ J := by
  induction l with
  | nil => simp
  | cons g l ih =>
    have hg : log g ∈ K := (K.mem_bchSubgroupOver g).mp (hl g List.mem_cons_self)
    have hl' : ∀ g ∈ l, g ∈ K.bchSubgroupOver := fun g hg => hl g (List.mem_cons_of_mem _ hg)
    have hprod : log l.prod ∈ K :=
      (K.mem_bchSubgroupOver l.prod).mp (K.bchSubgroupOver.list_prod_mem hl')
    have h := J.add_mem (K.bch_sub_add_mem J hJ hg hprod) (ih hl')
    rw [List.prod_cons, List.map_cons, List.sum_cons, log_mul]
    convert h using 1
    abel

/-- Inclusion of exponential subgroups is exactly inclusion of Lie subalgebras. -/
@[simp]
theorem bchSubgroup_le_bchSubgroup {K H : LieSubalgebra R L} :
    K.bchSubgroupOver ≤ H.bchSubgroupOver ↔ K ≤ H := by
  constructor
  · intro h x hx
    have hx' : exp x ∈ K.bchSubgroupOver := by simpa using hx
    have := h hx'
    simpa using this
  · intro h g hg
    exact (H.mem_bchSubgroupOver g).mpr (h ((K.mem_bchSubgroupOver g).mp hg))

/-- Exponential coordinates identify the intrinsic BCH group with its ambient subgroup. -/
def bchSubgroupEquiv (K : LieSubalgebra R L) : TauCeti.BCHGroup K ≃* K.bchSubgroupOver where
  toFun g := ⟨K.incl.bchGroupMap g, by simp⟩
  invFun g := exp ⟨log g.val, (K.mem_bchSubgroupOver _).mp g.property⟩
  left_inv g := by apply log.injective; apply Subtype.ext; simp
  right_inv g := by apply Subtype.ext; apply log.injective; simp
  map_mul' g h := Subtype.ext (map_mul K.incl.bchGroupMap g h)

/-- The subgroup equivalence exponentiates the ambient logarithm. -/
@[simp]
theorem coe_bchSubgroupEquiv (K : LieSubalgebra R L) (g : TauCeti.BCHGroup K) :
    (K.bchSubgroupEquiv g : TauCeti.BCHGroup L) = exp ((log g : K) : L) := by
  apply log.injective
  simp [bchSubgroupEquiv]

/-- The inverse equivalence has the same logarithm, regarded as an element of the subalgebra. -/
@[simp]
theorem coe_log_bchSubgroupEquiv_symm (K : LieSubalgebra R L) (g : K.bchSubgroupOver) :
    ((log (K.bchSubgroupEquiv.symm g) : K) : L) = log (g : TauCeti.BCHGroup L) := by
  simp [bchSubgroupEquiv]

/-- Exponentiation commutes with inverse images of Lie subalgebras. -/
@[simp]
theorem bchSubgroup_comap (K : LieSubalgebra R L') (f : L →ₗ⁅R⁆ L') :
    (K.comap f).bchSubgroupOver = K.bchSubgroupOver.comap f.bchGroupMap := by
  ext g
  simp

/-- Exponentiation commutes with images of Lie subalgebras. -/
@[simp]
theorem bchSubgroup_map (K : LieSubalgebra R L) (f : L →ₗ⁅R⁆ L') :
    (K.map f).bchSubgroupOver = K.bchSubgroupOver.map f.bchGroupMap := by
  ext g
  rw [mem_bchSubgroupOver]
  constructor
  · intro hg
    obtain ⟨x, hx, he⟩ := (K.mem_map f (log g)).mp hg
    refine ⟨exp x, by simpa using hx, ?_⟩
    rw [f.bchGroupMap_exp, he, exp_log]
  · rintro ⟨h, hh, rfl⟩
    exact (K.mem_map f _).mpr ⟨log h, (K.mem_bchSubgroupOver _).mp hh, by simp⟩

end LieSubalgebra

namespace LieHom

/-- The BCH group map has the exponential of the Lie kernel as its kernel. -/
@[simp]
theorem ker_bchGroupMap (f : L →ₗ⁅R⁆ L') :
    f.bchGroupMap.ker = f.ker.toLieSubalgebra.bchSubgroupOver := by
  ext g
  rw [MonoidHom.mem_ker, ← log.injective.eq_iff]
  simp

end LieHom

namespace LieIdeal

-- Restricting the ideal preserves the condition on logarithms.
private theorem bchSubgroupOver_eq_restrictScalars (I : LieIdeal R L) :
    I.toLieSubalgebra.bchSubgroupOver =
      (LieIdeal.toLieSubalgebra ℚ L (I.restrictScalars ℚ)).bchSubgroup := by
  ext g
  rw [LieSubalgebra.mem_bchSubgroupOver, LieSubalgebra.mem_bchSubgroup,
    LieIdeal.mem_toLieSubalgebra, LieIdeal.mem_toLieSubalgebra,
    LieSubmodule.mem_restrictScalars]

/-- Lie ideals exponentiate to normal subgroups. -/
instance bchSubgroupOver_normal (I : LieIdeal R L) : I.toLieSubalgebra.bchSubgroupOver.Normal := by
  rw [I.bchSubgroupOver_eq_restrictScalars]
  infer_instance

/-- Taking the quotient commutes with forming the BCH group. -/
def bchQuotientEquivOver (I : LieIdeal R L) :
    TauCeti.BCHGroup L ⧸ I.toLieSubalgebra.bchSubgroupOver ≃* TauCeti.BCHGroup (L ⧸ I) :=
  (QuotientGroup.quotientMulEquivOfEq I.bchSubgroupOver_eq_restrictScalars).trans
    ((LieIdeal.bchQuotientEquiv (I.restrictScalars ℚ)).trans
      (mapEquiv (I.quotientRestrictScalarsEquiv ℚ)))

/-- The quotient comparison is induced by the BCH map of the Lie quotient. -/
@[simp]
theorem bchQuotientEquivOver_mk (I : LieIdeal R L) (g : TauCeti.BCHGroup L) :
    I.bchQuotientEquivOver (QuotientGroup.mk g) = I.mkQ.bchGroupMap g := by
  rw [← exp_log g, bchQuotientEquivOver, MulEquiv.trans_apply, MulEquiv.trans_apply,
    QuotientGroup.quotientMulEquivOfEq_mk]
  -- The quotient class of an exponential is the coercion used by the rational comparison.
  change mapEquiv _ (LieIdeal.bchQuotientEquiv (I.restrictScalars ℚ)
    (exp (log g) : TauCeti.BCHGroup L)) = _
  rw [LieIdeal.bchQuotientEquiv_mk, mapEquiv_apply, map_exp, I.mkQ.bchGroupMap_exp,
    LieEquiv.coe_toLieHom, I.quotientRestrictScalarsEquiv_mk, I.mkQ_apply]

/-- The inverse quotient comparison sends an exponential class to the group class. -/
@[simp]
theorem bchQuotientEquiv_symm_exp_mk (I : LieIdeal R L) (x : L) :
    I.bchQuotientEquivOver.symm (exp (Submodule.Quotient.mk x : L ⧸ I)) =
      QuotientGroup.mk (exp x) := by
  apply I.bchQuotientEquivOver.symm_apply_eq.mpr
  simp

end LieIdeal

end
