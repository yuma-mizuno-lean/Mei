/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.PositiveDegrees.FinitelyGenerated
public import TauCeti.Algebra.PositiveDegrees.Word.Basic

/-!
# Bounded words of positive degree changes

A word of allowed nonzero increments has length at most the degree of its sum.
At a fixed degree cutoff there are finitely many such words: every increment
lies in the finite cutoff, and the word length is bounded. For words permitting
zero increments, filtering out zero preserves the sum and leaves at most the
cutoff number of entries. A positive degree map transports the bound through
its cutoff modulus. Thus arbitrary insertions of zero increments do not
enlarge the finite set of reduced degree itineraries. Finite encounter labels
also give finitely many records when each constant-degree block meets each label
at most once: a record has one such block before the first change and after each
change. Encounters acting by the identity on the decoration are retained in these
blocks without being counted as degree changes.

These are the degree-only bounds used for successive homogeneous component
changes. Geometric itineraries additionally carry encounter and chart data.
The increments retain their actual degrees, including nonzero degrees in the
kernel of a geometric projection. No finite generation, saturation, cancellation,
or group hypothesis is needed.
-/

public section

open TauCeti (PositiveDegrees PositiveDegreeMap)

namespace TauCeti.PositiveDegreeMap


variable {N M : Type*} [AddCommMonoid N] [AddCommMonoid M]
  {d : PositiveDegrees N} {e : PositiveDegrees M} (T : PositiveDegreeMap d e)

/-- A target cutoff bounds the source words through the specified cutoff modulus,
even when the positive degree map identifies different allowed increments. -/
theorem finite_preimage_degree_words (k : ℕ) :
    Set.Finite {l : List N | (∀ n ∈ l, n ∈ d.monoid ∧ n ≠ 0) ∧
      e.degree (T l.sum) ≤ k} := by
  apply (d.finite_wordCutoff (T.modulus k)).subset
  intro l hl
  exact d.mem_wordCutoff.mpr
    ⟨hl.1, T.degree_le k (d.monoid.list_sum_mem (fun n hn => (hl.1 n hn).1)) hl.2⟩

end TauCeti.PositiveDegreeMap
