# Moving scattering diagram results from Mei to Tau Ceti

The first proposed contribution is a common-path approximation theorem on
`TauCeti.CommonWallComplement`. It unlocks a test for equivalence of completed
diagrams **without assuming consistency**. The next two applications are local
label recovery and reconstruction from a prescribed group element.

This plan compares Mei at [89e818a8](https://github.com/yuma-mizuno-lean/Mei/tree/89e818a8)
with Tau Ceti at [9c8134de](https://github.com/TauCetiProject/TauCeti/tree/9c8134de).
The source paths below refer to Mei. The proposed targets use Tau Ceti's types.
The dependency update and the upstream contributions can be reviewed independently.

## What the update changes

| Upstream result | Consequence for the port |
| --- | --- |
| [Independent universes](https://github.com/TauCetiProject/TauCeti/pull/57981) and [labels in the original truncation](https://github.com/TauCetiProject/TauCeti/pull/57982) | State results directly on `TauCeti.KSComplex`. Keep the lattice, ambient space, coefficient ring and Lie algebra in independent universes. |
| [Joint meridians](https://github.com/TauCetiProject/TauCeti/pull/57657) | Use the upstream crossing word and its normal closure. Groupoid transport can consume this relation without a hypothesis that the complex covers the ambient space. |
| [Chamber transport](https://github.com/TauCetiProject/TauCeti/pull/61631) | For consistent diagrams, equality of transport from the positive to the negative degree point already characterizes equivalence. Reconstruction still needs a diagram realizing each prescribed transport. |

Mei fixes a sequence of complexes `C` as a parameter of `Mei.CompletedDiagram s d ℒ C`.
This lets different labellings share the same points and paths. Tau Ceti stores
the sequence in the diagram. Bundle `C` and the finite labellings once, prove that
forgetting the grading preserves finite path products, and use that equation to
transfer compatibility. Retain the indexed interface in Mei wherever dependent
wall indices occur. Prove the general results on the bundled diagram upstream.

## Proposed sequence of contributions

### 1. Approximate common paths and preserve finitely many crossing words

Start with [CommonPath](../Mei/Geometry/Convex/Polyhedron/CommonPath.lean) and
[CommonPerturbation](../Mei/Geometry/Convex/PolyhedralComplex/CommonPerturbation.lean).

* For countably many finite families of codimension-one polyhedral walls, fix
  endpoints off all walls and a **nonempty** list of interior vertices. Find a
  common admissible path with the same number of vertices, each within a given
  positive tolerance. Use `CommonWallComplement.exists_two_edges_in` to choose
  an intermediate point in a ball. A single prescribed edge with fixed
  endpoints need not be admissible.
* Add reindexing and prove that projection after reindexing agrees with direct
  projection. Then allow the endpoints to move. This matters when an endpoint
  permitted at order `k` lies on a wall at a higher order.
* Combine the free-endpoint statement with
  `Quiver.Path.exists_pos_crossingWord_eq_of_forall₂_dist_lt`. Take a common
  tolerance for the finitely many words being tested. The path must be
  admissible at every order, but only those selected words need to be preserved.

Test with two different families on one vertex list and with a closed path.
Check the order of the signed crossings, since a noncommutative product can
distinguish two lists containing the same events.

### 2. Detect equivalence on all-order paths

Port [KS/Equivalence](../Mei/Geometry/ScatteringDiagram/KS/Equivalence.lean)
to `TauCeti.CompletedDiagram`. For two diagrams with possibly different
sequences of complexes, prove that finite-order equivalence is equivalent to
equality of completed products on paths with equal lists of ambient vertices.

The forward implication follows by projection. For the converse, fix a cutoff
and two finite paths on the same vertices. Apply step 1 to both sequences
together, preserving the two words at that cutoff. Project the equality of the
new completed products to recover the original finite equality. Test the proof
on the empty path and a single edge as well as paths with interior vertices.
Keep both diagrams arbitrary throughout. A proof via chamber transport would
introduce a consistency assumption.

### 3. Recover local data and construct a representative

These are separate contributions with different hypotheses.

* **Local test.** In [LocalLabel/Equivalence](../Mei/Geometry/ScatteringDiagram/KS/LocalLabel/Equivalence.lean),
  compare germ labels at points regular for both diagrams at every order.
  Recover path products by comparing the labels at crossings and apply step 2.
  Do not assume consistency here either.
* **Realization.** Start from [Reconstruction/Basic](../Mei/Geometry/ScatteringDiagram/KS/Reconstruction/Basic.lean).
  Tau Ceti's arrangement takes an integral lattice map from `N →+ ℤ` into the
  ambient space. Mei starts from a lattice map from `N` into `V` and works on
  the continuous dual of `V`. First identify the evaluation hyperplanes under
  this specialization. Check that the normal orientations agree. Then define
  finite labels by the middle sign factor and prove the path product formula.
* **Completion.** Use compatibility of sign factors with truncation to assemble
  the finite representatives. Prove that the result is consistent and that its
  positive-to-negative transport is the input element. Apply the upstream
  transport criterion to obtain [existence and uniqueness of the parameter](../Mei/Geometry/ScatteringDiagram/KS/Reconstruction/Classification.lean)
  up to diagram equivalence. The underlying subdivisions need not be equal.
  Check the [rank-one](../Mei/Geometry/ScatteringDiagram/KS/Reconstruction/RankOne.lean)
  and [Heisenberg](../Mei/Geometry/ScatteringDiagram/KS/Reconstruction/Heisenberg.lean)
  examples for orientation and multiplication order.

Realization can proceed independently of steps 1 and 2. Its input is a group
element, whereas the local test compares two diagrams already given.

## How to retire each Mei proof

1. Check the [closed scattering diagram PRs](https://github.com/TauCetiProject/TauCeti/pulls?q=is%3Apr+state%3Aclosed+label%3Aroadmap%2FScatteringDiagrams)
   against the actual pinned source. A closed PR may be unmerged.
2. Port one statement with its smallest prerequisites, preserving attribution.
   Compile it in Tau Ceti without importing Mei. Compare quantifiers, universe
   levels, regularity assumptions and the order of path multiplication.
3. After the upstream merge, update the Mei pin, switch consumers to the new
   declaration and delete the duplicate proof. Keep a conversion lemma only
   where a downstream type or hypothesis differs.
4. Run `lake build`, `lake exe module-system` and `lake exe axioms` in Mei.
   The combined import catches duplicate declarations that separate module
   builds may miss.
