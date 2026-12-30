<!-- 392 algebra -->
# Parabolic Hilb versus Quot and torus links

[PDF, 37 pages](paper.pdf) · [TeX](paper.tex) · [Sections](parabolic/) · [Lean](../../standalone/curve-flags/formal/CommutingLifts/MarkedJets.lean)

A support theorem with moving flags gives a parabolic Macdonald
formula. For transverse projections with equal contact we obtain a
comparison for every composition. The paper also treats a single
branch with one Puiseux pair. The [torus link paper](../torus/) reuses
Sections 2–7. The lattice and wall arguments and the proof by a
pencil in this paper give separate proofs for these special cases.

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

Lean checks the character-trace lemma and strict triangular
nilpotence, the linear transversality and codimension arguments,
the diagonal moment recurrence and a complementary-subspace criterion.
It does not formalize geometric inputs, the support or generation
theorems, the comparison or the link formulas.

[Build and replay](../../standalone/curve-flags/) · 4 modules in the lists below · 9 axiom queries

| Check file | Replay | Selected declarations |
| --- | --- | --- |
| [parabolic](../../standalone/curve-flags/checks/parabolic-axioms.lean) | [List](../../standalone/curve-flags/evidence/parabolic-modules.list) | `Shift.Marked.character_trace`, `Shift.Marked.constrained`, `Shift.Moments.diagonal`, `Shift.Opposite.complementary` |

The checks print theorem statements and their axiom dependencies. Hypotheses
are part of the statements. The axiom lists alone do not record them.
