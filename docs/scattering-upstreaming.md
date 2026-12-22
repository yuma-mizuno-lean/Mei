# Migrating scattering diagrams from Mei to Tau Ceti

The next target is `TauCeti.CompletedDiagram.equivalent_iff_germLabel_eq`.
Two completed KS diagrams should be equivalent exactly when their completed
labels agree at every point regular at every cutoff for both diagrams.
Allow different complexes and inconsistent diagrams. A regular point can
lie on a wall. Testing only the common complement would see only identities.

## Port the local criterion in dependency order

### 1. Recover a finite label from a short crossing

Move the recovery argument from [finite germs](../Mei/Geometry/ScatteringDiagram/Germ.lean)
to `TauCeti.FiniteWallDiagram`. Use the following upstream results directly.

* For a regular point on a wall use
  `FinitePolyhedralComplex.eventually_exists_orderedCrossings_eq_singleton_midpoint`
  from `TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Word`.
  Given a vector on which the normal is positive, pass its **negative** to
  the theorem. The resulting segment runs from the positive side to the
  negative side, so its product is the label. Reversing it gives the inverse.
* For a point off the other diagram's walls use
  `WallComplement.eventually_exists_crossings_midpoint` from
  `TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Germ` to get an empty
  crossing set on the same segment. Choose the length by intersecting the
  two eventual conditions before extracting either segment.
* State the sign condition on a representative of the coorientation ray.
  Use `exists_pos_normal_eq_smul` to transfer positivity to the chosen
  normal. Compare the resulting products with `Equivalent.pathProduct_eq`.

Port the two consequences used by [KS germs](../Mei/Geometry/ScatteringDiagram/KS/Germ.lean).
When both diagrams have a wall through the point, compare their labels in
the common KS orientation. When just one does, prove its label is one.
Use `KSComplex.toFiniteWallDiagram` throughout. The finite result should
compile without `toMeiDiagram` or any Mei import.

### 2. Assemble a completed label

In [LocalLabel](../Mei/Geometry/ScatteringDiagram/KS/LocalLabel.lean), separate
the finite definitions through `localLabel_truncate` from the later lemmas
about rays. Move the finite definitions into Tau Ceti first. Their current
namespace is already `TauCeti.KSComplex`, so importing both copies would
cause a declaration collision.

Define `localLabel` by the unique wall at a regular point, with value one
off the walls. Prove `localLabel_eq_of_equivalent` using step 1. To compare
levels, truncate the higher level on its own complex, then use equivalence
with the lower level. This handles subdivisions that change with the cutoff.

On `TauCeti.CompletedDiagram` use `D.level k` and the resulting compatibility
to construct `germLabel`. Expose `projection_germLabel`. Derive equality
of completed labels from equivalence by applying `CompletedGroup.ext`.
Stop this step before the supported-ray and Lie bracket results. They are
unnecessary for the equivalence criterion.

### 3. Recover common path products from labels

Follow the [crossing-factor proof](../Mei/Geometry/ScatteringDiagram/KS/LocalLabel/Equivalence.lean).
Apply `CompletedDiagram.equivalent_iff_pathProduct_eq` and project to a
cutoff. Compare corresponding segments of paths with equal vertex lists.
Take the sorted union of their crossing times and insert identity factors
for missing crossings. At each time use regularity of the original paths
at every level to specialize the germ hypothesis, then project it to the
chosen cutoff. Preserve the order in which later crossings multiply on
the left.

The proof uses `weight_eq_of_map_vertices_eq` from
[Quiver.Path](../Mei/Combinatorics/Quiver/Path.lean). If needed, extract just
that lemma over Tau Ceti's path weights. Test distinct subdivisions, an
identity wall and a pair of noncommuting labels. Swapping the two crossings
must change the product in the last test.

## Switch Mei to the upstream result

1. Build the new Tau Ceti modules in isolation. Check that the final theorem
   takes arbitrary diagrams, requires regularity for both sequences and has
   no consistency, freeness or abelian-ray assumption.
2. Once a revision containing the theorem is available, update
   [the pin](../lake-manifest.json) and
   remove the duplicated finite declarations in the same change. For diagrams
   with chosen normals use [`FiniteWallDiagram.toTauCeti`](../Mei/Geometry/ScatteringDiagram/Finite.lean)
   and [`equivalent_toTauCeti_iff`](../Mei/Geometry/ScatteringDiagram/Equivalence.lean).
   For the completed KS comparison use
   [`equivalent_toTauCeti_iff`](../Mei/Geometry/ScatteringDiagram/KS/Equivalence.lean)
   and `D.toTauCeti` to specialize the upstream theorem to Mei's indexed
   complexes. Identify the two germ labels by their projections.
3. Switch [presentation recovery](../Mei/Geometry/ScatteringDiagram/KS/Presentation/Recovery.lean)
   and [homogeneous products](../Mei/Geometry/ScatteringDiagram/KS/LocalLabel/Product.lean).
   Delete the local crossing-factor proof and any unused conversions.
   Retain the ray and homogeneous results that still have no upstream proof.
4. Run `lake build`, `lake exe module-system` and `lake exe axioms` in Mei.
   Confirm that the old proof is gone and that the combined import has no
   duplicate declarations. The declaration audit cannot detect the same
   argument under two different names.

## Independent target for directed diagrams

Use [directed refinements](../Mei/Geometry/ScatteringDiagram/DirectedDiagram/Refinement.lean)
as the first test for a reusable comparison of common-path products.
The labels on [`D.toTauCeti`](../Mei/Geometry/ScatteringDiagram/DirectedDiagram/Basic.lean)
are restricted to rational scalars. The original labels live over the
coefficient ring. A comparison for a single refinement would repeat the
work of transporting path endpoints and indices for every subsequent use.

1. Reindex the active supports using [`active_toTauCeti`](../Mei/Geometry/ScatteringDiagram/DirectedDiagram/Adapted.lean).
   Prove that the induced path map preserves the ambient vertex list and
   intertwines the products via the finite scalar-restriction equivalence.
   Use [scalar restriction](../Mei/Geometry/ScatteringDiagram/DirectedDiagram/RestrictScalars.lean)
   to check the direction of the equivalence.
2. Transfer the assignment of nonidentity walls along the label equivalence.
   Apply the upstream `Refinement.levelPathProduct_eq` and pull back equality
   by injectivity. Test a subdivision with an identity wall and a path with
   noncommuting crossings.
3. Replace the local assignment-on-active-walls proof and use the comparison
   for the [general common-path relation](../Mei/Geometry/ScatteringDiagram/DirectedDiagram/Equivalence/Basic.lean).
   Preserve its statement for inconsistent diagrams. An endpoint transport
   comparison using consistency does not give that result.
