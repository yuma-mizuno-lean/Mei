/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mei.Geometry.ScatteringDiagram.DirectedDiagram.Basic
public import Mei.Geometry.Convex.Polyhedron.Path.LocalCrossing

/-!
# Combined labels at regular directed wall germs

At a fixed cutoff, all active walls through a point outside singular support have
normals with a common kernel (`DirectedDiagram.ker_normal_eq_of_mem_support`) and
commuting labels. Their combined label in a transverse direction is the unordered
product of the signed projected labels. Every enumeration gives the same value.
Its logarithm is the signed sum of the incident logarithms. Any segment
crossing precisely this germ computes that label, and sufficiently
short transverse segments realize it. These are the local crossing values used
when replacing an indexed wall presentation by an adapted polyhedral complex.

The construction uses `DirectedDiagram.activeLabels_commute`, the grouped products
of `WallComplement.segmentPathProduct`, and the short-segment isolation theorem
`WallComplement.eventually_exists_crossings_iff`. The logarithm formula uses
`TauCeti.BCHGroup.exp_sum_of_lie_eq_zero`. The sign convention follows
Travis Mandel, *Scattering diagrams, theta functions, and refined tropical curve
counts*, [arXiv:1503.06183v5](https://arxiv.org/abs/1503.06183v5), equation (8).
-/

public section

open TauCeti (WallComplement singularSupport mem_singularSupport
  affineSpan_eq_of_notMem_singularSupport)

open TauCeti (PositiveDegrees IsPositiveGrading)

open TauCeti (DirectedWallSpaces)

noncomputable section

open Set Filter Topology TauCeti.WallComplement

namespace Mei.DirectedDiagram

variable {Γ Λ R L V : Type*} [AddCommGroup Γ] [AddCommGroup Λ]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L] [DecidableEq Γ]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} {d : PositiveDegrees Γ}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {i : Λ →+ V} {h : TauCeti.Toric.IsIntegralLattice i}
  {H : DirectedWallSpaces ρ ℒ} {ι : Type*}
  (D : DirectedDiagram (d := d) h H ι)

/-- Active walls through a point outside the singular support of the active walls have normals
with the same kernel. -/
theorem ker_normal_eq_of_mem_support {k : ℕ} {θ : V}
    (hθ : θ ∉ singularSupport fun j : D.active k => (D.wall j).support) {a b : D.active k}
    (ha : θ ∈ (D.wall a).support) (hb : θ ∈ (D.wall b).support) :
    LinearMap.ker (h.realCharacter (D.wall a).normal) =
      LinearMap.ker (h.realCharacter (D.wall b).normal) := by
  rw [← (D.wall a).direction_support, ← (D.wall b).direction_support]
  exact congrArg AffineSubspace.direction (affineSpan_eq_of_notMem_singularSupport
    (W := fun j : D.active k => (D.wall j).support) hθ ha hb)

/-- The signed combined label of all active indexed walls through a regular point.
The vector is the crossing velocity: positive normal evaluation contributes the
inverse label. In geometric applications it is transverse to the incident walls. -/
def combinedLabel (k : ℕ) (θ v : V)
    (hθ : θ ∉ singularSupport (fun j : D.active k => (D.wall j).support)) :
    d.truncatedGroup ℒ k := by
  classical
  let S := (Set.toFinite {j : D.active k | θ ∈ (D.wall j).support}).toFinset
  exact S.noncommProd
    (fun j => TauCeti.CompletedGroup.projection k (D.wall j).label ^
      (if 0 < h.realCharacter (D.wall j).normal v then -1 else 1 : ℤ)) (by
    intro a ha b hb _
    have ha : θ ∈ (D.wall a).support := by simpa [S] using ha
    have hb : θ ∈ (D.wall b).support := by simpa [S] using hb
    exact (D.activeLabels_commute k a b
      (affineSpan_eq_of_notMem_singularSupport
        (W := fun j : D.active k => (D.wall j).support) hθ ha hb)).zpow_zpow _ _)

/-- Any finite set containing exactly the active incident indices computes the
combined label, independently of the proof of commutation. -/
theorem combinedLabel_eq_noncommProd (k : ℕ) (θ v : V)
    (hθ : θ ∉ singularSupport (fun j : D.active k => (D.wall j).support))
    (S : Finset (D.active k)) (hS : ∀ j, j ∈ S ↔ θ ∈ (D.wall j).support)
    (comm : (S : Set (D.active k)).Pairwise (fun a b =>
      Commute (TauCeti.CompletedGroup.projection k (D.wall a).label ^
        (if 0 < h.realCharacter (D.wall a).normal v then -1 else 1 : ℤ))
        (TauCeti.CompletedGroup.projection k (D.wall b).label ^
          (if 0 < h.realCharacter (D.wall b).normal v then -1 else 1 : ℤ)))) :
    D.combinedLabel k θ v hθ = S.noncommProd
      (fun j => TauCeti.CompletedGroup.projection k (D.wall j).label ^
        (if 0 < h.realCharacter (D.wall j).normal v then -1 else 1 : ℤ)) comm := by
  classical
  unfold combinedLabel
  apply Finset.noncommProd_congr _ (fun _ _ => rfl)
  ext j
  simpa using (hS j).symm

/-- Every enumeration without repetitions of the active incident walls gives the
same combined label. Repeated supports with distinct indices remain separate factors. -/
theorem combinedLabel_eq_prod (k : ℕ) (θ v : V)
    (hθ : θ ∉ singularSupport (fun j : D.active k => (D.wall j).support))
    (l : List (D.active k)) (hl : l.Nodup)
    (hm : ∀ j, j ∈ l ↔ θ ∈ (D.wall j).support) :
    D.combinedLabel k θ v hθ =
      (l.map fun j : D.active k => TauCeti.CompletedGroup.projection k (D.wall j).label ^
        (if 0 < h.realCharacter (D.wall j).normal v then -1 else 1 : ℤ)).prod := by
  classical
  unfold combinedLabel
  have hs : (Set.toFinite {j : D.active k | θ ∈ (D.wall j).support}).toFinset =
      l.toFinset := by ext j; simpa using (hm j).symm
  exact (Finset.noncommProd_congr hs (fun _ _ => rfl) _).trans
    (Finset.noncommProd_toFinset l _ _ hl)

open scoped Classical in
/-- At a regular germ, the logarithm of the combined label is the signed sum of
the incident wall logarithms. No global commutativity or consistency is required. -/
theorem log_combinedLabel_eq_sum (k : ℕ) (θ v : V)
    (hθ : θ ∉ singularSupport (fun j : D.active k => (D.wall j).support)) :
    let _ := Fintype.ofFinite (D.active k)
    TauCeti.BCHGroup.log (D.combinedLabel k θ v hθ) = ∑ j : D.active k,
      if θ ∈ (D.wall j).support then
        (if 0 < h.realCharacter (D.wall j).normal v then -1 else 1 : ℤ) •
          TauCeti.BCHGroup.log (L := d.truncatedLie ℒ k)
            (TauCeti.CompletedGroup.projection k (D.wall j).label) else 0 := by
  classical
  let := Fintype.ofFinite (D.active k)
  let S := Finset.univ.filter fun j : D.active k => θ ∈ (D.wall j).support
  let a (j : D.active k) : d.truncatedLie ℒ k :=
    (if 0 < h.realCharacter (D.wall j).normal v then -1 else 1 : ℤ) •
      TauCeti.BCHGroup.log (L := d.truncatedLie ℒ k)
        (TauCeti.CompletedGroup.projection k (D.wall j).label)
  have hlie : (S : Set (D.active k)).Pairwise fun b c => ⁅a b, a c⁆ = 0 := by
    intro b hb c hc _
    have hb : θ ∈ (D.wall b).support := (Finset.mem_filter.mp hb).2
    have hc : θ ∈ (D.wall c).support := (Finset.mem_filter.mp hc).2
    have hdir : (affineSpan ℝ (D.wall b).support).direction =
        (affineSpan ℝ (D.wall c).support).direction := by
      by_contra hne
      exact hθ (mem_singularSupport.mpr (Or.inr ⟨b, c, hne, hb, hc⟩))
    simp only [a, zsmul_lie, lie_zsmul,
      (D.wall b).lie_log_projection_eq_zero_of_direction_eq (D.wall c) hdir k,
      smul_zero]
  have he : TauCeti.BCHGroup.exp (∑ j ∈ S, a j) = D.combinedLabel k θ v hθ := by
    have hx (j : D.active k) : TauCeti.BCHGroup.exp (a j) =
        TauCeti.CompletedGroup.projection k (D.wall j).label ^
          (if 0 < h.realCharacter (D.wall j).normal v then -1 else 1 : ℤ) := by
      exact (TauCeti.BCHGroup.exp_zsmul _ _).trans
        (congrArg (fun g : TauCeti.BCHGroup (d.truncatedLie ℒ k) =>
          g ^ (if 0 < h.realCharacter (D.wall j).normal v then -1 else 1 : ℤ))
          (TauCeti.BCHGroup.exp_log (L := d.truncatedLie ℒ k) _))
    have hc := hlie.imp fun _ _ hij => TauCeti.BCHGroup.commute_exp_of_lie_eq_zero hij
    simp only [hx] at hc
    rw [TauCeti.BCHGroup.exp_sum_of_lie_eq_zero S a hlie,
      D.combinedLabel_eq_noncommProd k θ v hθ S (by simp [S]) hc]
    exact Finset.noncommProd_congr rfl (fun j _ => hx j) _
  rw [← he, TauCeti.BCHGroup.log_exp]
  exact Finset.sum_filter _ _

/-- Lowering the cutoff projects a regular combined label to the combined label
of the surviving walls, for every vector `v`. Walls killed by truncation
contribute no factor. -/
theorem truncation_combinedLabel {k l : ℕ} (hkl : k ≤ l) (θ v : V)
    (hl : θ ∉ singularSupport (fun j : D.active l => (D.wall j).support))
    (hk : θ ∉ singularSupport (fun j : D.active k => (D.wall j).support)) :
    (d.truncationMap ℒ hkl).bchGroupMap (D.combinedLabel l θ v hl) =
      D.combinedLabel k θ v hk := by
  classical
  let S := (Set.toFinite {j : D.active l | θ ∈ (D.wall j).support}).toFinset
  let T := (Set.toFinite {j : D.active k | θ ∈ (D.wall j).support}).toFinset
  let emb : D.active k ↪ D.active l :=
    ⟨Set.inclusion (D.active_mono hkl), Set.inclusion_injective _⟩
  have hs : T.map emb ⊆ S := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
    simpa [S, T, emb] using hb
  have hz : ∀ a ∈ S, a ∉ T.map emb →
      TauCeti.CompletedGroup.projection k (D.wall a).label ^
        (if 0 < h.realCharacter (D.wall a).normal v then -1 else 1 : ℤ) = 1 := by
    intro a ha hnot
    have hinactive : a.val ∉ D.active k := by
      intro hak
      apply hnot
      exact Finset.mem_map.mpr ⟨⟨a.val, hak⟩, by simpa [T, S] using ha, rfl⟩
    have hone : TauCeti.CompletedGroup.projection k (D.wall a).label = 1 := by
      simpa only [mem_active, not_not] using hinactive
    simp only [hone, one_zpow]
  let arrow := (CategoryTheory.homOfLE hkl).op
  let F := ((d.bchTower ℒ).map arrow).hom
  have hproj (a : D.active l) : F (TauCeti.CompletedGroup.projection l (D.wall a).label) =
      TauCeti.CompletedGroup.projection k (D.wall a).label :=
    TauCeti.CompletedGroup.map_projection k l hkl (D.wall a).label
  rw [← d.groupTower_map_hom ℒ arrow]
  unfold combinedLabel
  -- Give the finite wall sets explicitly so the homomorphism can map their products.
  change F (S.noncommProd _ _) = T.noncommProd _ _
  refine (Finset.map_noncommProd S _ _ F).trans ?_
  -- Expose each signed projected label for the power and projection formulas.
  change S.noncommProd
    (fun j => F (TauCeti.CompletedGroup.projection l (D.wall j).label ^
      (if 0 < h.realCharacter (D.wall j).normal v then -1 else 1 : ℤ))) _ = _
  simp only [map_zpow, hproj]
  generalize_proofs _ hcS hcT
  exact ((Finset.noncommProd_map T emb _ (hcS.mono (Finset.coe_subset.mpr hs))).symm.trans
    (Finset.noncommProd_subset hs _ hcS hz)).symm

/-- A point on no active wall has trivial combined label. -/
@[simp]
theorem combinedLabel_eq_one_of_forall_notMem (k : ℕ) (θ v : V)
    (hθ : θ ∉ singularSupport (fun j : D.active k => (D.wall j).support))
    (hoff : ∀ j : D.active k, θ ∉ (D.wall j).support) :
    D.combinedLabel k θ v hθ = 1 := by
  exact (D.combinedLabel_eq_prod k θ v hθ [] (by simp) (by simp [hoff])).trans (by rfl)

/-- Positive rescaling of a crossing velocity preserves the combined label. -/
@[simp]
theorem combinedLabel_smul_pos (k : ℕ) (θ v : V)
    (hθ : θ ∉ singularSupport (fun j : D.active k => (D.wall j).support))
    {r : ℝ} (hr : 0 < r) : D.combinedLabel k θ (r • v) hθ = D.combinedLabel k θ v hθ := by
  classical
  unfold combinedLabel
  apply Finset.noncommProd_congr rfl
  intro j _
  simp only [map_smul, smul_eq_mul, mul_pos_iff_of_pos_left hr]
  rfl

/-- Reversing a transverse crossing direction inverts the combined label. -/
@[simp]
theorem combinedLabel_neg (k : ℕ) (θ v : V)
    (hθ : θ ∉ singularSupport (fun j : D.active k => (D.wall j).support))
    (hv : ∀ j : D.active k, θ ∈ (D.wall j).support →
      h.realCharacter (D.wall j).normal v ≠ 0) :
    D.combinedLabel k θ (-v) hθ = (D.combinedLabel k θ v hθ)⁻¹ := by
  classical
  unfold combinedLabel
  refine (Finset.noncommProd_congr rfl
    (g := fun j : D.active k =>
      (TauCeti.CompletedGroup.projection k (D.wall j).label ^
        (if 0 < h.realCharacter (D.wall j).normal v then -1 else 1 : ℤ))⁻¹)
    ?_ _).trans (Finset.noncommProd_inv _ _ _)
  intro j hj
  have hne := hv j (by simpa using hj)
  have hsign : (if 0 < h.realCharacter (D.wall j).normal (-v) then -1 else 1 : ℤ) =
      -(if 0 < h.realCharacter (D.wall j).normal v then -1 else 1 : ℤ) := by
    rw [map_neg]
    split_ifs <;> norm_num <;> grind
  rw [hsign, zpow_neg]

/-- At any parameter of an admissible segment, the simultaneous crossing
product is the combined label at the corresponding point, with the segment's
velocity. This also holds when no wall is crossed at that parameter. -/
theorem crossingEventProduct_eq_combinedLabel (k : ℕ)
    {x y : WallComplement (fun j : D.active k => (D.wall j).support)} (e : x ⟶ y)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    crossingEventProduct (fun j : D.active k => h.realCharacter (D.wall j).normal)
        (fun j => TauCeti.CompletedGroup.projection k (D.wall j).label)
        (D.activeLabels_commute k) e t =
      D.combinedLabel k (AffineMap.lineMap x.val y.val t) (y.val - x.val)
        (e.down.regular t ht) := by
  classical
  let S := crossingWalls x y t
  let f := fun j : D.active k =>
    (j, (if 0 < h.realCharacter (D.wall j).normal (y.val - x.val) then -1 else 1 : ℤ))
  rw [D.combinedLabel_eq_prod k _ _ _ S.toList S.nodup_toList (fun j => by
    simp only [Finset.mem_toList, S, mem_crossingWalls, mem_crossings, ht, true_and])]
  rw [crossingEventProduct_eq_prod _ _ _ e t (S.toList.map f)
    (S.nodup_toList.map (fun _ _ he => (Prod.mk.inj he).1)) (fun ⟨j, r⟩ => by
      simp only [List.mem_map, Finset.mem_toList, S, mem_crossingWalls, f,
        Prod.mk.injEq, mem_signedCrossingEvent]
      constructor
      · rintro ⟨a, ha, rfl, hr⟩
        exact ⟨ha, hr.symm⟩
      · rintro ⟨ha, hr⟩
        exact ⟨j, ha, rfl, hr.symm⟩)]
  simp only [List.map_map, f, Function.comp_def]

/-- A segment meeting precisely one regular wall germ computes its combined label
in the direction of the segment, including all coincident indexed walls. -/
theorem levelPathProduct_toPath_eq_combinedLabel (k : ℕ)
    {x y : WallComplement (fun j : D.active k => (D.wall j).support)} (e : x ⟶ y)
    (θ : V) (hθ : θ ∉ singularSupport (fun j : D.active k => (D.wall j).support))
    (t : ℝ) (hcross : ∀ j s, (j, s) ∈ crossings x y ↔
      θ ∈ (D.wall j).support ∧ s = t) :
    D.levelPathProduct k e.toPath = D.combinedLabel k θ (y.val - x.val) hθ := by
  classical
  rw [D.levelPathProduct_eq_wallPathProduct k e.toPath (D.activeLabels_commute k),
    Quiver.Path.wallPathProduct_toPath]
  unfold combinedLabel
  apply segmentPathProduct_eq_noncommProd_of_crossings
  simpa using hcross

/-- Arbitrarily short transverse segments through a regular point realize its
combined label at the given cutoff. -/
theorem eventually_exists_levelPathProduct_eq_combinedLabel (k : ℕ) (θ v : V)
    (hθ : θ ∉ singularSupport (fun j : D.active k => (D.wall j).support))
    (hv : ∀ j : D.active k, θ ∈ (D.wall j).support →
      h.realCharacter (D.wall j).normal v ≠ 0) :
    ∀ᶠ a : ℝ in 𝓝[>] 0,
      ∃ (x y : WallComplement (fun j : D.active k => (D.wall j).support)) (e : x ⟶ y),
        x.val = θ - a • v ∧ y.val = θ + a • v ∧
        D.levelPathProduct k e.toPath = D.combinedLabel k θ v hθ := by
  let := h.finiteDimensional
  have htrans (j : D.active k) (hj : θ ∈ (D.wall j).support) :
      v ∉ (affineSpan ℝ (D.wall j).support).direction := by
    rw [(D.wall j).direction_support, LinearMap.mem_ker]
    exact hv j hj
  filter_upwards [eventually_exists_crossings_iff
    (fun j : D.active k => (D.wall j).isConvexPolyhedron.isClosed) hθ htrans,
    self_mem_nhdsWithin] with a ha ha0
  obtain ⟨x, y, e, hx, hy, hcross⟩ := ha
  refine ⟨x, y, e, hx, hy, ?_⟩
  rw [D.levelPathProduct_toPath_eq_combinedLabel k e θ hθ (1 / 2) hcross]
  have hd : y.val - x.val = (2 * a) • v := by rw [hx, hy]; module
  rw [hd, D.combinedLabel_smul_pos k θ v hθ (by have ha0 : 0 < a := ha0; positivity)]

end Mei.DirectedDiagram
