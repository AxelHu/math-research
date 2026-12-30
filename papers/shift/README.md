<!-- 391 algebra -->
# Hilb versus Quot for curves with smooth branches

[PDF, 20 pages](paper.pdf) · [TeX](paper.tex) · [Sections](shift/) · [Lean](../../standalone/curve-flags/formal/CommutingLifts/ShearFiltration.lean)

We give a sufficient condition on the equivariant homology of standard
truncations for the Hilb-vs-Quot comparison. It permits nonfree
modules. The examples include equal contact, one less tangent branch
and pairwise minima through six branches. The comparison in the last
case includes odd cohomology and keeps track of degree and weight.
See also [weight defects](../defect/).

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

Lean checks the linear arguments about survival in the slope
filtration, the direct sum decomposition and an intrinsic description
of the filtration from a Lefschetz lowering operator. Constructing the
strata, maps and lifts and proving the Hodge, perverse and link
comparisons are arguments in the paper.

[Build and replay](../../standalone/curve-flags/) · 3 modules in the lists below · 10 axiom queries

| Check file | Replay | Selected declarations |
| --- | --- | --- |
| [shift](../../standalone/curve-flags/checks/shift-axioms.lean) | [List](../../standalone/curve-flags/evidence/shift-modules.list) | `Shift.Layers.onto`, `Shift.Layers.split_limit`, `Shift.Lefschetz.intrinsic_eq`, `Shift.Lefschetz.compare` |

The checks print theorem statements and their axiom dependencies. Hypotheses
are part of the statements. The axiom lists alone do not record them.
