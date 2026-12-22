# Moving scattering diagram results from Mei to Tau Ceti

The next upstream contribution is a local criterion for equivalence of
completed KS diagrams. Tau Ceti already detects equivalence on common
all-order paths, even for inconsistent diagrams. Start from that theorem.

This guide compares [Mei before the update](https://github.com/yuma-mizuno-lean/Mei/tree/2563fb7b)
with [Tau Ceti at 6126d8b4](https://github.com/TauCetiProject/TauCeti/tree/6126d8b4e2adda5ea6204123aea00939e34c7212/TauCeti/Geometry/ScatteringDiagram)
on Lean 4.38.0-rc2. The exact revisions are in [the manifest](../lake-manifest.json).
Module names below are relative to `TauCeti.Geometry.ScatteringDiagram` unless
qualified explicitly.

## What to reuse

| Upstream change | Entry point and scope |
| --- | --- |
| [Common paths and completed equivalence](https://github.com/TauCetiProject/TauCeti/pull/63113) | Use `CompletedDiagram.equivalent_iff_pathProduct_eq` in `KS.Completion`. For two finite tests on the same vertices, `exists_translate_projection_pathProduct_eq` moves both by one small vector. It preserves their projected products. |
| [Finite wall diagrams](https://github.com/TauCetiProject/TauCeti/pull/63148) | `FiniteWallDiagram.ofNormals` records coorientations as rays. Use `KSComplex.pathProduct_toFiniteWallDiagram` to compare with the crossing word computed using the original normals. |
| [Supported rays and indexed walls](https://github.com/TauCetiProject/TauCeti/pull/63143) | `KS.Ray` provides `wallRay`, `degree_mem_wallRay` and the ray description of the label subgroup. Check `HasUniqueDiv N` where the older proof used freeness. In `KS.IndexedWall.Basic` the cone witness is called `exists_pointedCone_coe_eq`. |
| [Coefficient maps](https://github.com/TauCetiProject/TauCeti/pull/63133) | Use `KS.Map` for `KSComplex.map` and `CompletedDiagram.mapDiagram`. Use `PositiveDegrees.map_reconstructFinite` and `mapDiagram_reconstruct` from `KS.Reconstruction.Map`. These give equality, including when a label becomes trivial. |
| [Changes of degree](https://github.com/TauCetiProject/TauCeti/pull/63147) | Use `KS.Reconstruction.ChangeDegree` for consistent classes. A coefficient map over the identity degree map is a separate operation. |
| [Non-stabilizing complexes](https://github.com/TauCetiProject/TauCeti/pull/63155) and [rank one](https://github.com/TauCetiProject/TauCeti/pull/63160) | `KS.Alternating` gives consistency and prescribed transport. `KS.Reconstruction.RankOne.Basic` computes labels in dimension one. Use the Heisenberg examples to check multiplication order. |
| [Refinement](https://github.com/TauCetiProject/TauCeti/pull/63141) and [coordinate changes](https://github.com/TauCetiProject/TauCeti/pull/63473) | Use `Path.Crossing.Refinement` for crossing products and `WallSpace.CoordinateChange` for the ray and completed BCH equivalences. The inverse laws are public even when the underlying definitions are opaque. |
| [Scalar restriction](https://github.com/TauCetiProject/TauCeti/pull/63153) | `DirectedDiagram.RestrictScalars` compares active walls, products and consistency. For maps with a kernel, use the inclusion of active sets and the induced path map. |
| [Skew Lie algebras](https://github.com/TauCetiProject/TauCeti/pull/63161) | Use `TauCeti.Algebra.Lie.SkewForm.Grading` and `Radical`. The basic bracket and grading lemmas are `single_lie_single` and `mem_grading_iff`. Use `d.mem_positiveSupport` to unpack the support condition. |
| [Tropical pairings](https://github.com/TauCetiProject/TauCeti/pull/63174) | Use `TauCeti.Algebra.Lie.TropicalVertex.Pairing.Basic` for composition and `FiniteIndex` for embeddings. The scalar ring of `t.rationalDualExtendEquiv R ht` is explicit. |
| [Function walls](https://github.com/TauCetiProject/TauCeti/pull/63152) | Import `FunctionWall.Basic`, `Exp` or `Completion`. The declarations live in `TauCeti.GradedAlgebra`. Use `WallFunctionCompatible` for a tower of weight-zero units and [Mei's map theorem](../Mei/RingTheory/GradedAlgebra/FunctionWall/Map.lean) for a change of filtration with cutoff function `l`. |
| [Directed completion step](https://github.com/TauCetiProject/TauCeti/pull/64328) and [cylinders](https://github.com/TauCetiProject/TauCeti/pull/64675) | Check the hypotheses of `DirectedDiagram.Correction.Step` at a single successor cutoff. Use `DirectedWall.Cylinder` for the first projection. Iteration, passage to a limit and comparison of diagrams require separate arguments. |
| [Half-spaces and examples](https://github.com/TauCetiProject/TauCeti/pull/63168) | Use `DirectedWall.HalfSpace` and `DirectedWall.Examples` for the geometry and examples. Use `withLabelOver` in [Mei's directed walls](../Mei/Geometry/ScatteringDiagram/DirectedWall/Basic.lean) to put the original label over `R` on an upstream wall. |
| [Uniqueness](https://github.com/TauCetiProject/TauCeti/pull/63172) | Use `DirectedDiagram.outgoingCompletion_unique` for transport equivalence. The homogeneous escape lemma is private. For a comparison on arbitrary common paths check the consistency hypotheses before applying transport equivalence. |
| [Wall-annihilating actions](https://github.com/TauCetiProject/TauCeti/pull/63182) | Import `WallSpace.Action.Basic` for `TauCeti.IsWallAnnihilating` and `WallSpace.Action.TropicalVertex` or `WallSpace.Action.Quantum` for the corresponding actions. |
| [Shifted gradings](https://github.com/TauCetiProject/TauCeti/pull/63185) | Use `TauCeti.Algebra.PositiveDegrees.Shifted` and `TauCeti.Algebra.Lie.Graded.Shifted.Basic`. The [module filtration](../Mei/LinearAlgebra/GradedModule/Shifted/Basic.lean) bundles the upstream submodules as `shiftedFiltrationM`. Use `ShiftedCompletion` and `shiftedLieFiltrationM` for the corresponding Mei types. |
| [Completed BCH and enveloping units](https://github.com/TauCetiProject/TauCeti/pull/63150) | Import `TauCeti.Algebra.Lie.UniversalEnveloping.Completed.BCH` and `TauCeti.RingTheory.FilteredAlgebra.Bialgebra`. Use `AlgFiltration.completedExpPrimitiveEquiv` for the exponential and `TauCeti.HopfAlgebra.dynkinOperator` for Dynkin reconstruction. |
| [Cofinality](https://github.com/TauCetiProject/TauCeti/pull/63352) | Use `TauCeti.Algebra.Lie.UniversalEnveloping.Cofinality` for the degree bound. Check abelianness before using the converse from the abelian case. A bound on generating degrees also applies to nonabelian examples. |

## Retired imports

Use the right column to locate the replacement result. Both columns give
full module names. The Heisenberg example now states inequivalence of the
reconstructed diagrams in `TauCeti.not_equivalent_reconstruct_heisenberg`.
Its proof detects noncommutation at order two. The old standalone theorem
about a product of exponentials is no longer exported.

| Removed from Mei | Upstream entry point |
| --- | --- |
| `Mei.Algebra.Lie.Heisenberg.Completion` | `TauCeti.Geometry.ScatteringDiagram.KS.Reconstruction.Heisenberg` |
| `Mei.Algebra.Lie.Logarithmic.Pairing.FiniteIndex` | `TauCeti.Algebra.Lie.TropicalVertex.Pairing.FiniteIndex` |
| `Mei.Algebra.Lie.Skew.Basic` | `TauCeti.Algebra.Lie.SkewForm.Basic` |
| `Mei.Algebra.Lie.Skew.Radical` | `TauCeti.Algebra.Lie.SkewForm.Radical` |
| `Mei.Algebra.Lie.UniversalEnveloping.BCH.Basic` | `TauCeti.Algebra.Lie.UniversalEnveloping.Completed.BCH` |
| `Mei.Algebra.Lie.UniversalEnveloping.BCH.Completion` | `TauCeti.Algebra.Lie.UniversalEnveloping.Completed.BCH` |
| `Mei.Algebra.Lie.UniversalEnveloping.Dynkin.Basic` | `TauCeti.Algebra.Lie.UniversalEnveloping.Dynkin` |
| `Mei.Geometry.Convex.Polyhedron.Path.Refinement` | `TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Refinement` |
| `Mei.Geometry.Convex.Polyhedron.Rational.Cone` | `TauCeti.Analysis.Convex.Polyhedron.Rational.Cone` |
| `Mei.Geometry.ScatteringDiagram.DirectedWall.Examples` | `TauCeti.Geometry.ScatteringDiagram.DirectedWall.Examples` |
| `Mei.Geometry.ScatteringDiagram.KS.Completion.Alternating` | `TauCeti.Geometry.ScatteringDiagram.KS.Alternating` |
| `Mei.Geometry.ScatteringDiagram.KS.Reconstruction.Basic` | `TauCeti.Geometry.ScatteringDiagram.KS.Reconstruction.Basic` |
| `Mei.Geometry.ScatteringDiagram.KS.Reconstruction.Heisenberg` | `TauCeti.Geometry.ScatteringDiagram.KS.Reconstruction.Heisenberg` |
| `Mei.RingTheory.Derivation.Exp` | `TauCeti.RingTheory.Derivation.Exp` |
| `Mei.RingTheory.Derivation.Grading` | `TauCeti.RingTheory.GradedAlgebra.Derivation` |
| `Mei.RingTheory.FilteredAlgebra.TensorProduct.Exp` | `TauCeti.RingTheory.FilteredAlgebra.Bialgebra` |
| `Mei.RingTheory.GradedAlgebra.FunctionWall.Basic` | `TauCeti.Geometry.ScatteringDiagram.FunctionWall.Basic` |
| `Mei.RingTheory.GradedAlgebra.FunctionWall.Completion` | `TauCeti.Geometry.ScatteringDiagram.FunctionWall.Completion` |
| `Mei.RingTheory.GradedAlgebra.FunctionWall.Exp` | `TauCeti.Geometry.ScatteringDiagram.FunctionWall.Exp` |
| `Mei.RingTheory.HopfAlgebra.Dynkin` | `TauCeti.Algebra.HopfAlgebra.Dynkin` |

## Comparing the two interfaces

* **Paths.** Translation moves the endpoints. For fixed endpoints and prescribed
  interior vertices use [CommonPath](../Mei/Geometry/Convex/Polyhedron/CommonPath.lean).
  Its fixed-endpoint approximation requires a nonempty interior list. Use
  `CommonWallComplement.reindexPrefunctor` from `Path.Common` for projections.
* **Finite diagrams.** Mei's [finite diagram](../Mei/Geometry/ScatteringDiagram/Finite.lean)
  stores an actual normal on each wall. Passing to a coorientation forgets
  positive rescaling. Use `KSComplex.toMeiDiagram` to retain the normals.
  Compare products via the same signed crossing word.
  Do not identify a chosen representative of a ray with the original vector.
* **Completed diagrams.** [Mei.CompletedDiagram](../Mei/Geometry/ScatteringDiagram/KS/Completion.lean)
  fixes a sequence `C` in its type. Tau Ceti stores it as a field. Use
  `toTauCeti` to bundle the levels and `ofTauCeti` to recover an indexed
  diagram over the resulting sequence. For reconstruction
  use `reconstruct_complex` and `reconstruct_level_heq` when the two wall
  types are only propositionally equal.
* **Coefficients.** Keep `wallGroupOver` for labels in the original group
  over `R`. The rational wall-group equivalence alone has a different carrier.
  [CoordinateChange](../Mei/Geometry/ScatteringDiagram/WallSpace/CoordinateChange.lean)
  restricts the upstream completed equivalence to these subgroups.

  [`completedRayGroupOver`](../Mei/Algebra/Lie/BCH/Ray/Basic.lean) is the
  inverse image of the rational `completedRaySubgroup` under scalar restriction.
  Transport support at each cutoff using `truncatedRestrictScalarsEquiv_decompose`.
  For [indexed walls](../Mei/Geometry/ScatteringDiagram/KS/IndexedWall.lean)
  use `toTauCeti` for geometry and `toCompletedWallFamily` for products over `R`.
* **Completion coordinates.** Use `completedBCHExp` on the upstream inverse
  limit. On the filtration completion use
  [`filtrationBCHExp`](../Mei/Algebra/Lie/BCH/Coordinates.lean), which first
  applies `completionLieEquivLimit`. The same comparison gives
  [`completedLieToU`](../Mei/Algebra/Lie/UniversalEnveloping/CompletedLie.lean).
  For [actions on completed modules](../Mei/Algebra/Lie/Filtered/Module.lean)
  also transport the coefficient module by `completionEquivTowerLimit`.
  Compare the maps by projecting to each quotient. For the degree derivation
  replace Mei's `gradingDerivation` with `TauCeti.GradedAlgebra.degreeDerivation`.
* **Lie algebras.** [Skew grading](../Mei/Algebra/Lie/Skew/Grading.lean)
  re-exports the upstream algebra for Mei's factorization results.
  [Logarithmic pairings](../Mei/Algebra/Lie/Logarithmic/Pairing/Basic.lean)
  infer the degree and spatial maps from context and act on finitely
  supported logarithmic vector fields. Use the upstream pairing laws
  before passing to these fields. In monomial calculations the upstream
  formula returns `m p * r` for the coefficient of degree `n + p`.
* **Rank one.** For a general rank-one lattice use
  `reconstructFinite_label_of_finrank_eq_one`. Mei's `reconstruct_label_int`
  applies it to the projection of a completed label. For the noncommutative
  test case import `KS.Reconstruction.Heisenberg` directly.

## Next contribution — equivalence from local labels

1. Port [finite local labels and their projections](../Mei/Geometry/ScatteringDiagram/KS/LocalLabel.lean)
   to `TauCeti.KSComplex`. At a regular point use the unique wall label when
   the point lies on a wall and the identity otherwise. Prove compatibility
   with truncation before assembling a completed label.
2. Compare two sequences of complexes at every point outside both singular
   supports at every cutoff. The point may lie on a wall. Requiring it to
   lie in both wall complements would discard the labels to be compared.
3. Use [the crossing-factor argument](../Mei/Geometry/ScatteringDiagram/KS/LocalLabel/Equivalence.lean)
   to recover equality on common paths. Apply the upstream all-order criterion.
   For the reverse implication recover the finite labels at each cutoff and
   use extensionality of the completed group. Keep both diagrams arbitrary.

Test a trivial label, two different subdivisions and a path with
noncommuting crossings. A proof via chamber transport would require consistency.

## Checklist for the next update

1. Compare the [closed scattering PRs](https://github.com/TauCetiProject/TauCeti/pulls?q=is%3Apr+state%3Aclosed+label%3Aroadmap%2FScatteringDiagrams)
   with the actual revision in the manifest. Check merge status and inspect
   the pinned source, including changes under algebra and convex geometry.
2. Compare the full types, universes, scalar towers, cutoff conventions and
   multiplication order. Search for renamed results and proofs in other
   namespaces. Check that public imports expose the needed computation rules.
3. For equivalent presentations, construct a comparison once and transport
   the result through it. Test support, projection and multiplication order.
   A difference in field names alone does not justify a separate proof.
4. Switch callers, remove duplicate proofs and keep only conversions or
   stronger statements with a documented use. For a new upstream contribution,
   compile it without importing Mei and preserve attribution.
5. Run `lake build`, `lake exe module-system` and `lake exe axioms`.
   A combined import can reveal declaration collisions hidden by isolated builds.
