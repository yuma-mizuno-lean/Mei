# Moving scattering diagram results from Mei to Tau Ceti

The first proposed contribution is a common-path approximation theorem on
`TauCeti.CommonWallComplement`. It unlocks a test for equivalence of completed
diagrams **without assuming consistency**. The next application is a test
using local labels. Tau Ceti already reconstructs a consistent diagram from
each prescribed group element.

This plan compares Mei at [89e818a8](https://github.com/yuma-mizuno-lean/Mei/tree/89e818a8)
with Tau Ceti at [9c8134de](https://github.com/TauCetiProject/TauCeti/tree/9c8134de).
The source paths below refer to Mei. The proposed targets use Tau Ceti's types.
The dependency update and the upstream contributions can be reviewed independently.

## What the update changes

| Upstream result | Consequence for the port |
| --- | --- |
| [Independent universes](https://github.com/TauCetiProject/TauCeti/pull/57981) and [labels in the original truncation](https://github.com/TauCetiProject/TauCeti/pull/57982) | State results directly on `TauCeti.KSComplex`. Keep the lattice, ambient space, coefficient ring and Lie algebra in independent universes. |
| [Joint meridians](https://github.com/TauCetiProject/TauCeti/pull/57657) | Use the upstream crossing word and its normal closure. Groupoid transport can consume this relation without a hypothesis that the complex covers the ambient space. |
| [Chamber transport](https://github.com/TauCetiProject/TauCeti/pull/61631) | For consistent diagrams, equality of transport from the positive to the negative degree point already characterizes equivalence. |
| [Finite reconstruction](https://github.com/TauCetiProject/TauCeti/blob/9c8134de/TauCeti/Geometry/ScatteringDiagram/KS/Reconstruction/Basic.lean), [path products](https://github.com/TauCetiProject/TauCeti/blob/9c8134de/TauCeti/Geometry/ScatteringDiagram/KS/Reconstruction/PathProduct.lean), [completion](https://github.com/TauCetiProject/TauCeti/blob/9c8134de/TauCeti/Geometry/ScatteringDiagram/KS/Reconstruction/Completion.lean) and [classification](https://github.com/TauCetiProject/TauCeti/blob/9c8134de/TauCeti/Geometry/ScatteringDiagram/KS/Reconstruction/Equiv.lean) | Specialize these to `KSSpace.continuousDual h` and use the arrangement of `h.continuousDual`. The rank-one and Heisenberg examples test the specialization. |

Mei fixes a sequence of complexes `C` as a parameter of `Mei.CompletedDiagram s d ℒ C`.
This lets different labellings share the same points and paths. Tau Ceti stores
the sequence in the diagram. Bundle `C` and the finite labellings once, prove that
forgetting the grading preserves finite path products, and use that equation to
transfer compatibility. Retain the indexed interface in Mei wherever dependent
wall indices occur. Prove the general results on the bundled diagram upstream.

## Proposed sequence of contributions

### 1. Approximate common paths and preserve finitely many crossing words

Start with [CommonPath](https://github.com/yuma-mizuno-lean/Mei/blob/89e818a8/Mei/Geometry/Convex/Polyhedron/CommonPath.lean) and
[CommonPerturbation](https://github.com/yuma-mizuno-lean/Mei/blob/89e818a8/Mei/Geometry/Convex/PolyhedralComplex/CommonPerturbation.lean).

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

Port [KS/Equivalence](https://github.com/yuma-mizuno-lean/Mei/blob/89e818a8/Mei/Geometry/ScatteringDiagram/KS/Equivalence.lean)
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

### 3. Recover local data

In [LocalLabel/Equivalence](https://github.com/yuma-mizuno-lean/Mei/blob/89e818a8/Mei/Geometry/ScatteringDiagram/KS/LocalLabel/Equivalence.lean),
compare germ labels at points regular for both diagrams at every order.
Recover path products by comparing the labels at crossings and apply step 2.
Keep the statement independent of consistency.

## A separate contribution for coefficient maps

In [Reconstruction/Basic](https://github.com/yuma-mizuno-lean/Mei/blob/89e818a8/Mei/Geometry/ScatteringDiagram/KS/Reconstruction/Basic.lean),
a graded Lie map over the identity degree map preserves the reconstructed
complex exactly. The two Lie algebras can differ. The upstream theorem
`reconstructFinite_degree_eq` compares two elements of the same truncated
group. Generalize it to compare the degrees chosen on the same arrangement
for two different graded Lie algebras. The choice only depends on the wall.
This lets Mei prove equality of coorientations using the public API.

Next prove naturality of the labels using the middle sign factor at a common
relative interior point. Pass to completed diagrams by projecting at each
cutoff. Check [Heisenberg](https://github.com/yuma-mizuno-lean/Mei/blob/89e818a8/Mei/Geometry/ScatteringDiagram/KS/Reconstruction/Heisenberg.lean)
for multiplication order and [rank one](https://github.com/yuma-mizuno-lean/Mei/blob/89e818a8/Mei/Geometry/ScatteringDiagram/KS/Reconstruction/RankOne.lean)
for the first cutoff with a nontrivial wall. This work is independent of
the common-path approximation theorem.

## Other gaps identified by the bump

* **Completed reconstruction on a fixed sequence.** The upstream
  `reconstruct_complex` and `reconstruct_level` give equalities at each cutoff.
  Add a public computation rule for the entire bundled reconstruction, or
  expose its definition. This would let Mei identify the indexed and bundled
  diagrams without unfolding a private implementation. Test the rule by
  transporting a common path and checking both distinguished degree points.
  The indexed type itself can stay in Mei.
* **Directed diagrams over a coefficient ring.** Tau Ceti's
  [wall group](https://github.com/TauCetiProject/TauCeti/blob/9c8134de/TauCeti/Geometry/ScatteringDiagram/WallSpace/Group.lean)
  uses rational scalars. Mei needs labels in the original completed group
  over `R`. Pull the subgroup back along the completed restriction-of-scalars
  equivalence. First prove the finite logarithm membership criterion. Then
  show that the equivalence preserves the active indices at every cutoff,
  followed by the ordered path product. These statements would allow reuse
  of the rational diagram results while retaining the original label type.
  Check a wall whose projection becomes trivial and a pair of successive
  crossings whose labels do not commute.

For each gap, first try the pinned public API. If it already gives the
statement by specialization, switch the Mei consumer immediately. Propose
an upstream lemma when the missing statement makes sense on Tau Ceti's own
types. Keep conversions specific to Mei local.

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
