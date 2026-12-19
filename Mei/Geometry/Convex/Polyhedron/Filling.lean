/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Geometry.ScatteringDiagram.Path.Filling
public import TauCeti.Geometry.ScatteringDiagram.Path.Subdivision
public import Mei.Geometry.Convex.Polyhedron.AdmissiblePath

/-!
# Admissible filling grids with fixed boundary

A continuous square with polygonal admissible boundary sides has an admissible
grid subordinate to any open cover of its image. Every boundary vertex stays on
the original parameterized boundary; only interior vertices are perturbed. The
original patch and the convex hull of its perturbed corners remain in one cover
member. Thus local relations can be assembled without changing the filled loop.

Apply `TauCeti.WallComplement.exists_admissible_filling_grid_of_sides` with
no breakpoints. Each boundary edge is a subsegment of a given affine side.
Neither the square nor its boundary is required to be embedded or nondegenerate.
-/

public section

open TauCeti.WallComplement

open TauCeti (WallComplement)

noncomputable section

open Set
open scoped unitInterval

namespace Mei.Convex

variable {V ι : Type*} {κ : Sort*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Finite ι]

/-- Subdivide a square with affine admissible sides under an open cover, keeping
all boundary vertices fixed. The mesh avoids boundary wall crossings, so each
boundary edge is an admissible subsegment of the original side. Every original
patch and the convex hull of its new corners lie in a common cover member.
Interior vertices can be perturbed by less than any prescribed positive tolerance. -/
theorem exists_admissible_filling_grid_fixed_boundary
    (W : ι → Set V) (hpoly : ∀ j, TauCeti.IsConvexPolyhedron (W j))
    (hdim : ∀ j, Module.finrank ℝ (affineSpan ℝ (W j)).direction + 1 =
      Module.finrank ℝ V)
    (x : Fin 2 × Fin 2 → WallComplement W)
    (e₁ : ∀ b : Fin 2, x (0, b) ⟶ x (1, b))
    (e₂ : ∀ a : Fin 2, x (a, 0) ⟶ x (a, 1))
    (f : C(↥unitInterval × ↥unitInterval, V))
    (hf₁ : ∀ (b : Fin 2) (s : unitInterval),
      f (s, if b = 0 then 0 else 1) =
        AffineMap.lineMap (x (0, b)).val (x (1, b)).val (s : ℝ))
    (hf₂ : ∀ (a : Fin 2) (s : unitInterval),
      f (if a = 0 then 0 else 1, s) =
        AffineMap.lineMap (x (a, 0)).val (x (a, 1)).val (s : ℝ))
    (U : κ → Set V) (hU : ∀ j, IsOpen (U j)) (hcover : ∀ z, ∃ j, f z ∈ U j)
    {η : ℝ} (hη : 0 < η) :
    ∃ (n : ℕ) (t : ℕ → unitInterval), 0 < n ∧ t 0 = 0 ∧ Monotone t ∧ t n = 1 ∧
      ∃ v : Fin (n + 1) × Fin (n + 1) → WallComplement W,
        (∀ c, c.1 = 0 ∨ c.1 = Fin.last n ∨ c.2 = 0 ∨ c.2 = Fin.last n →
          (v c).val = f (t c.1, t c.2)) ∧
        (∀ c, dist (v c).val (f (t c.1, t c.2)) < η) ∧
      ∃ (_ : ∀ (a : Fin n) (b : Fin (n + 1)),
          v (a.castSucc, b) ⟶ v (a.succ, b))
        (_ : ∀ (a : Fin (n + 1)) (b : Fin n),
          v (a, b.castSucc) ⟶ v (a, b.succ)),
      ∀ a b : Fin n, ∃ j,
        MapsTo f (Icc (t a) (t (a + 1)) ×ˢ Icc (t b) (t (b + 1))) (U j) ∧
        convexHull ℝ (range (fun c : Fin 2 × Fin 2 =>
          (v (⟨a.val + c.1.val, by omega⟩, ⟨b.val + c.2.val, by omega⟩)).val)) ⊆ U j := by
  classical
  -- Boundary crossings give a finite set of forbidden mesh times.
  let S := (⋃ b : Fin 2,
      Prod.snd '' WallComplement.crossings (x (0, b)) (x (1, b))) ∪
    ⋃ a : Fin 2, Prod.snd '' WallComplement.crossings (x (a, 0)) (x (a, 1))
  have hS : S.Countable :=
    ((finite_iUnion fun b => (e₁ b).down.finite_crossings.image Prod.snd).union
      (finite_iUnion fun a => (e₂ a).down.finite_crossings.image Prod.snd)).countable
  have hend (z : ℝ) (hz : z = 0 ∨ z = 1) : z ∉ S := by
    have he (a b : WallComplement W) : z ∉ Prod.snd '' WallComplement.crossings a b := by
      rintro ⟨⟨j, s⟩, hs, rfl⟩
      have hs' := (WallComplement.mem_crossings a b j s).mp hs
      rcases hz with rfl | rfl
      · exact a.notMem j (by simpa only [AffineMap.lineMap_apply_zero] using hs'.2)
      · exact b.notMem j (by simpa only [AffineMap.lineMap_apply_one] using hs'.2)
    simpa only [S, mem_union, mem_iUnion, not_or, not_exists] using
      And.intro (fun b => he (x (0, b)) (x (1, b)))
        (fun a => he (x (a, 0)) (x (a, 1)))
  -- Each side is one affine segment, indexed by the corresponding `Fin 2` coordinate.
  have hrow (s r : unitInterval) (hr : r = 0 ∨ r = 1) :
      ∃ b : Fin 2, f (s, r) = AffineMap.lineMap (x (0, b)).val (x (1, b)).val (s : ℝ) := by
    rcases hr with rfl | rfl
    · exact ⟨0, by simpa using hf₁ 0 s⟩
    · exact ⟨1, by simpa using hf₁ 1 s⟩
  have hcol (s r : unitInterval) (hr : r = 0 ∨ r = 1) :
      ∃ a : Fin 2, f (r, s) = AffineMap.lineMap (x (a, 0)).val (x (a, 1)).val (s : ℝ) := by
    rcases hr with rfl | rfl
    · exact ⟨0, by simpa using hf₂ 0 s⟩
    · exact ⟨1, by simpa using hf₂ 1 s⟩
  have hSside (s r : unitInterval) (hr : r = 0 ∨ r = 1) (hs : (s : ℝ) ∉ S) (j : ι) :
      f (s, r) ∉ W j ∧ f (r, s) ∉ W j := by
    obtain ⟨b, hb⟩ := hrow s r hr
    obtain ⟨a, ha⟩ := hcol s r hr
    have hmem {a b : WallComplement W} {y : V}
        (hy : y = AffineMap.lineMap a.val b.val (s : ℝ)) (hj : y ∈ W j) :
        (s : ℝ) ∈ Prod.snd '' WallComplement.crossings a b :=
      ⟨(j, s), (WallComplement.mem_crossings _ _ _ _).mpr ⟨s.property, hy ▸ hj⟩, rfl⟩
    exact ⟨fun hj => hs (Or.inl (mem_iUnion.mpr ⟨b, hmem hb hj⟩)),
      fun hj => hs (Or.inr (mem_iUnion.mpr ⟨a, hmem ha hj⟩))⟩
  -- Boundary edges are subsegments of the given sides.
  have hsub {a b : WallComplement W} (e : a ⟶ b) (g : unitInterval → V)
      (hg : ∀ s, g s = AffineMap.lineMap a.val b.val (s : ℝ)) (s₁ s₂ : unitInterval)
      (h₁ : ∀ j, g s₁ ∉ W j) (h₂ : ∀ j, g s₂ ∉ W j) :
      AdmissibleSegment (⟨g s₁, h₁⟩ : WallComplement W) ⟨g s₂, h₂⟩ :=
    e.down.subsegment s₁.property s₂.property (hg s₁) (hg s₂)
  have hside (s₁ s₂ r : unitInterval) (hr : r = 0 ∨ r = 1) (_ : s₁ ≤ s₂)
      (hs₁ : (s₁ : ℝ) ∉ S) (hs₂ : (s₂ : ℝ) ∉ S)
      (_ : ∀ τ ∈ (∅ : Finset unitInterval), τ ≤ s₁ ∨ s₂ ≤ τ) :
      AdmissibleSegment (⟨f (s₁, r), fun j => (hSside s₁ r hr hs₁ j).1⟩ : WallComplement W)
        ⟨f (s₂, r), fun j => (hSside s₂ r hr hs₂ j).1⟩ ∧
      AdmissibleSegment (⟨f (r, s₁), fun j => (hSside s₁ r hr hs₁ j).2⟩ : WallComplement W)
        ⟨f (r, s₂), fun j => (hSside s₂ r hr hs₂ j).2⟩ := by
    have hr' := hr
    rcases hr' with rfl | rfl
    · exact ⟨hsub (e₁ 0) (fun s => f (s, 0)) (fun s => by simpa using hf₁ 0 s) s₁ s₂
          (fun j => (hSside s₁ 0 hr hs₁ j).1) (fun j => (hSside s₂ 0 hr hs₂ j).1),
        hsub (e₂ 0) (fun s => f (0, s)) (fun s => by simpa using hf₂ 0 s) s₁ s₂
          (fun j => (hSside s₁ 0 hr hs₁ j).2) (fun j => (hSside s₂ 0 hr hs₂ j).2)⟩
    · exact ⟨hsub (e₁ 1) (fun s => f (s, 1)) (fun s => by simpa using hf₁ 1 s) s₁ s₂
          (fun j => (hSside s₁ 1 hr hs₁ j).1) (fun j => (hSside s₂ 1 hr hs₂ j).1),
        hsub (e₂ 1) (fun s => f (1, s)) (fun s => by simpa using hf₂ 1 s) s₁ s₂
          (fun j => (hSside s₁ 1 hr hs₁ j).2) (fun j => (hSside s₂ 1 hr hs₂ j).2)⟩
  obtain ⟨n, t, hn, ht0, htmono, ht1, -, -, v, hv, hd, he, he', hgrid⟩ :=
    exists_admissible_filling_grid_of_sides hpoly hdim f S hS (hend 0 (Or.inl rfl))
      (hend 1 (Or.inr rfl)) hSside ∅ (by simp) hside U (fun z =>
        (hcover z).imp fun j hj => (hU j).mem_nhds hj) hη
  exact ⟨n, t, hn, ht0, htmono, ht1, v, hv, hd, fun a b => ⟨he a b⟩,
    fun a b => ⟨he' a b⟩, hgrid⟩

end Mei.Convex
