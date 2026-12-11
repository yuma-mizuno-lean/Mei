/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mei.Geometry.Convex.PolyhedralCochain.Stokes.Endpoint
public import Mei.Geometry.Convex.PolyhedralCochain.ParameterSubdivision
public import Mei.Geometry.Convex.PolyhedralCochain.Crossing
import Mei.Topology.Order.LocalRelation
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Endpoint Stokes along admissible polygonal paths

The pairing of the complete signed boundary of a finite full-dimensional
potential along an admissible polygonal path is its target point evaluation
minus its source point evaluation. In particular, the boundary has zero pairing
around every admissible loop. The wall family must contain every participating
facet; it may be infinite and may contain additional walls and repeated supports.

The result combines the local endpoint formula
`PolyhedralCochain.exists_ball_intersectionPairing_coboundaryPresentation_eq_sub`
with `OrientedCell.intersectionPairing_subdivide`. Restricting admissibility with
`WallComplement.restrictPrefunctor` to one wall per participating facet makes the
crossing parameters finite (`AdmissibleSegment.finite_crossings`). This gives a
dense set of allowed cut parameters, to which `Dense.rel_of_locally` applies.
Coefficients may have torsion and lie in a module over any associative ring.

The transport formula `Quiver.Path.wallCrossingSum_eq_sub_of_eq_coboundary`
applies to any wall cochain equal to this boundary in the cochain quotient. It
uses `PolyhedralCochain.intersectionPairing_eq_of_ofFinsupp_eq` and
`Quiver.Path.addWeightOfEPs_intersectionPairing_eq_neg_wallCrossingSum`, so
subdivision and orientation relations are retained.
-/

public section

open TauCeti (OrientedCell PolyhedralCochain)

open TauCeti (WallComplement AdmissiblePLPath mem_singularSupport)

noncomputable section

open Set TauCeti.WallComplement

namespace TauCeti.PolyhedralCochain

open Mei

variable {N V R E ι : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : TauCeti.Toric.IsIntegralLattice i}
  [Ring R] [AddCommGroup E] [Module R E]
  {W : ι → Set V}

/-- Pairing the signed boundary of a full-dimensional potential with an
admissible segment gives its endpoint difference. Every participating facet
must occur in the wall family, which need not be finite. No shortness condition
is required. -/
theorem intersectionPairing_coboundaryPresentation_eq_sub_of_admissible
    (f : OrientedCell h 0 →₀ E)
    (hf : ∀ P ∈ f.support, ∀ τ ∈ P.boundaryFacets, ∃ j, τ.carrier = W j)
    {x y : WallComplement W} (e : x ⟶ y) :
    OrientedCell.intersectionPairing (R := R) ![x.val, y.val]
        (coboundaryPresentation (R := R) f) =
      OrientedCell.intersectionPairing (R := R) ![y.val] f -
        OrientedCell.intersectionPairing (R := R) ![x.val] f := by
  classical
  let g := coboundaryPresentation (R := R) f
  let φ := AffineMap.lineMap (k := ℝ) x.val y.val
  -- Only the finitely many participating facets need to constrain cut vertices.
  let J := Σ P : f.support, P.val.boundaryFacets
  let j : J → ι := fun a => (hf a.1.val a.1.property a.2.val a.2.property).choose
  have hcover : ∀ P ∈ f.support, ∀ τ ∈ P.boundaryFacets,
      ∃ a : J, τ.carrier = W (j a) := by
    intro P hP τ hτ
    exact ⟨⟨⟨P, hP⟩, ⟨τ, hτ⟩⟩, (hf P hP τ hτ).choose_spec⟩
  let r := restrictPrefunctor W j
  -- Every cut outside the finite crossing set is an allowed subdivision vertex.
  let B := Prod.snd '' crossings (r.obj x) (r.obj y)
  have hB : B.Finite := (r.map e).down.finite_crossings.image Prod.snd
  have hallowed (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (htB : t ∈ Bᶜ) (a : J) :
      φ t ∉ W (j a) := by
    intro hj
    apply htB
    refine ⟨(a, t), (mem_crossings (r.obj x) (r.obj y) a t).mpr ⟨ht, ?_⟩, rfl⟩
    simpa only [r, restrictPrefunctor_obj_val, Function.comp_apply] using hj
  have hfacets (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (htB : t ∈ Bᶜ) :
      ∀ P ∈ f.support, ∀ τ ∈ P.boundaryFacets, φ t ∉ τ.carrier := by
    intro P hP τ hτ
    obtain ⟨j, hj⟩ := hcover P hP τ hτ
    rw [hj]
    exact hallowed t ht htB j
  have hsupport : ∀ τ ∈ g.support, ∃ a : J, τ.carrier = W (j a) := by
    intro τ hτ
    obtain ⟨P, hP, hτ⟩ := Finset.mem_biUnion.mp
        (support_coboundaryPresentation_subset f hτ)
    exact hcover P hP τ hτ
  have hends : (0 : ℝ) ∈ Bᶜ ∧ (1 : ℝ) ∈ Bᶜ := by
    constructor
    · rintro ⟨⟨a, t⟩, ht, he⟩
      have hm := (mem_crossings (r.obj x) (r.obj y) a t).mp ht
      have ht0 : t = 0 := he
      exact (r.obj x).notMem a
        (by simpa only [ht0, AffineMap.lineMap_apply_zero] using hm.2)
    · rintro ⟨⟨a, t⟩, ht, he⟩
      have hm := (mem_crossings (r.obj x) (r.obj y) a t).mp ht
      have ht1 : t = 1 := he
      exact (r.obj y).notMem a
        (by simpa only [ht1, AffineMap.lineMap_apply_one] using hm.2)
  -- Glue the local Stokes identities, composing only at allowed parameters.
  have hglobal := (hB.countable.dense_compl ℝ).rel_of_locally zero_le_one hends.1 hends.2
    (fun u v => OrientedCell.intersectionPairing (R := R) ![φ u, φ v] g =
      OrientedCell.intersectionPairing (R := R) ![φ v] f -
        OrientedCell.intersectionPairing (R := R) ![φ u] f) ?_ ?_
  · simpa only [φ, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] using hglobal
  · intro u hu v hv w hw hus hvs hws huv hvw huvrel hvwrel
    rcases huv.eq_or_lt with rfl | huv
    · exact hvwrel
    rcases hvw.eq_or_lt with rfl | hvw
    · exact huvrel
    have hwu : 0 < w - u := by linarith
    have ht : (v - u) / (w - u) ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (sub_pos.mpr huv) hwu, (div_lt_one hwu).mpr (by linarith)⟩
    have hparam : AffineMap.lineMap u w ((v - u) / (w - u)) = v := by
      rw [AffineMap.lineMap_apply_module', smul_eq_mul, div_mul_cancel₀ _ hwu.ne']
      ring
    have hvertex : φ v = AffineMap.lineMap (φ u) (φ w) ((v - u) / (w - u)) := by
      rw [← AffineMap.apply_lineMap, hparam]
    rw [OrientedCell.intersectionPairing_subdivide g
      (hvertex ▸ lineMap_mem_segment ℝ _ _ (mem_Icc_of_Ioo ht))
      (fun τ hτ => by
        obtain ⟨j, hj⟩ := hsupport τ hτ
        rw [hj]
        exact hallowed v hv hvs j), huvrel, hvwrel]
    abel
  · intro t ht
    -- Regularity includes the excluded crossing parameters, so the local
    -- identity can be applied across, rather than just between, crossings.
    obtain ⟨ε, hε, he⟩ :=
      exists_ball_intersectionPairing_coboundaryPresentation_eq_sub (R := R) f (φ t)
        (by
          intro P hP τ hτ
          obtain ⟨j, hj⟩ := hf P hP τ hτ
          rw [hj]
          exact fun hfront => e.down.regular t ht
            (mem_singularSupport.mpr (Or.inl ⟨j, hfront⟩)))
    have hc : Continuous φ := by fun_prop
    obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.mp
      (hc.continuousAt.eventually (Metric.ball_mem_nhds (φ t) hε))
    refine ⟨δ, hδ, fun u hu v hv hut hvt hus hvs _ => ?_⟩
    exact he (φ u) (hnear (Metric.mem_ball.mp hut)) (φ v)
      (hnear (Metric.mem_ball.mp hvt)) (hfacets u hu hus) (hfacets v hv hvs)

/-- The sum of boundary pairings along an admissible polygonal path is the
endpoint difference of the potential. Thus it depends only on the endpoints,
including for constant paths and loops. -/
theorem addWeightOfEPs_intersectionPairing_coboundaryPresentation_eq_sub
    (f : OrientedCell h 0 →₀ E)
    (hf : ∀ P ∈ f.support, ∀ τ ∈ P.boundaryFacets, ∃ j, τ.carrier = W j)
    {x y : WallComplement W} (p : AdmissiblePLPath x y) :
    p.addWeightOfEPs (fun u v => OrientedCell.intersectionPairing (R := R)
        ![u.val, v.val] (coboundaryPresentation (R := R) f)) =
      OrientedCell.intersectionPairing (R := R) ![y.val] f -
        OrientedCell.intersectionPairing (R := R) ![x.val] f := by
  induction p with
  | nil => simp only [Quiver.Path.addWeightOfEPs_nil, sub_self]
  | cons p e ih =>
    rw [Quiver.Path.addWeightOfEPs_cons, ih,
      intersectionPairing_coboundaryPresentation_eq_sub_of_admissible f hf e]
    abel

end TauCeti.PolyhedralCochain

namespace Quiver.Path

open Mei

variable {N V R E ι : Type*} [AddCommGroup N]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : TauCeti.Toric.IsIntegralLattice i}
  [Ring R] [AddCommGroup E] [Module R E] [Fintype ι]
  {σ : ι → OrientedCell h 1}
  {x y : WallComplement (fun j => (σ j).carrier)}

/-- A wall cochain equal to the boundary of a full-dimensional potential has
additive transport given by the source value minus the target value. Equality
is in the cochain quotient, including subdivision and orientation relations.
The path is admissible for the indexed walls, which also contain all facets
of the potential presentation. -/
theorem wallCrossingSum_eq_sub_of_eq_coboundary
    (p : AdmissiblePLPath x y) (ν : ι → V →ₗ[ℝ] ℝ) (c : ι → E)
    (hν : ∀ j, c j ≠ 0 → ∀ v, SignType.sign (ν j v) =
      (σ j).orientation.evalSign (fun _ : Fin 1 => v))
    (f : OrientedCell h 0 →₀ E)
    (hf : ∀ υ ∈ f.support, ∀ τ ∈ υ.boundaryFacets, ∃ j, τ.carrier = (σ j).carrier)
    (hboundary : ∑ j, PolyhedralCochain.mk (R := R) (σ j) (c j) =
      PolyhedralCochain.coboundaryOfFinsupp (R := R) f) :
    p.wallCrossingSum ν c =
      OrientedCell.intersectionPairing (R := R) ![x.val] f -
        OrientedCell.intersectionPairing (R := R) ![y.val] f := by
  classical
  let g := ∑ j, Finsupp.single (σ j) (c j)
  have hboundary' : PolyhedralCochain.ofFinsupp (R := R) g =
      PolyhedralCochain.ofFinsupp
        (PolyhedralCochain.coboundaryPresentation (R := R) f) := by
    simpa only [g, map_sum, PolyhedralCochain.ofFinsupp_single,
      PolyhedralCochain.ofFinsupp_coboundaryPresentation,
      PolyhedralCochain.coboundaryOfFinsupp] using hboundary
  have hsegment {a b : WallComplement (fun j => (σ j).carrier)} (e : a ⟶ b) :
      OrientedCell.intersectionPairing (R := R) ![a.val, b.val] g =
        OrientedCell.intersectionPairing (R := R) ![b.val] f -
          OrientedCell.intersectionPairing (R := R) ![a.val] f := by
    rw [PolyhedralCochain.intersectionPairing_eq_of_ofFinsupp_eq
      hboundary']
    · exact PolyhedralCochain.intersectionPairing_coboundaryPresentation_eq_sub_of_admissible
        f hf e
    · intro τ hτ
      obtain ⟨j, _, hj⟩ := Finsupp.mem_support_finsetSum τ hτ
      obtain ⟨rfl, _⟩ := (Finsupp.mem_support_single _ _ _).mp hj
      exact e.down.isTransverse_orientedCell j
    · intro τ hτ
      obtain ⟨υ, hυ, hτ⟩ := Finset.mem_biUnion.mp
        (PolyhedralCochain.support_coboundaryPresentation_subset f hτ)
      obtain ⟨j, hj⟩ := hf υ hυ τ hτ
      have ht := e.down.isTransverse_orientedCell j
      rcases ht with ⟨hfront, hl⟩
      rw [← hj] at hfront hl
      exact ⟨hfront, hl⟩
  have hpath : p.addWeightOfEPs (fun a b =>
      OrientedCell.intersectionPairing (R := R) ![a.val, b.val] g) =
        OrientedCell.intersectionPairing (R := R) ![y.val] f -
          OrientedCell.intersectionPairing (R := R) ![x.val] f := by
    induction p with
    | nil => simp only [addWeightOfEPs_nil, sub_self]
    | cons p e ih => rw [addWeightOfEPs_cons, ih, hsegment e]; abel
  rw [addWeightOfEPs_intersectionPairing_eq_neg_wallCrossingSum p ν c hν] at hpath
  simpa only [neg_neg, neg_sub] using congrArg Neg.neg hpath

end Quiver.Path
