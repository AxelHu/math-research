<!-- 356 algebra -->
# Balanced fusion at the two ends of type A

[PDF, 36 pages](paper.pdf) · [TeX](paper.tex) · [Sections](endpoint-fusion/) · [Lean](../../standalone/llt-graphs/formal/CommutingLifts/EndpointFusionEuler.lean)

For weights supported on the end nodes, minimum overlap realizes
the truncated Weyl module. Maximum overlap measures the ambient image.
The intermediate products have explicit kernel sequences and graded
characters. Sections 21 and 22 apply them to mixed differences.

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

The endpoint files cover centralizer counts, defects, marked factors,
exterior contractions and character inversion from the triangular expansion.
The [supplement](supplement/) proves the small-residue cases independently
by a periodic complex. Its two check files cover the divided difference,
exterior homotopy, pencil and periodic arguments. The geometric descent,
support-variety application, identification with fusion products and
mixed-difference theorem use paper proofs.

[Build and replay](../../standalone/llt-graphs/) · 28 modules in the lists below · 88 axiom queries

| Check file | Replay | Selected declarations |
| --- | --- | --- |
| [endpoint-loss](../../standalone/llt-graphs/checks/endpoint-loss-axioms.lean) | [List](../../standalone/llt-graphs/evidence/endpoint-loss-modules.list) | `Strings.centralizer`, `Strata.incidence`, `Strata.reduced` |
| [endpoint-marked](../../standalone/llt-graphs/checks/endpoint-marked-axioms.lean) | [List](../../standalone/llt-graphs/evidence/endpoint-marked-modules.list) | `Rank.marks`, `Insert.exact`, `LastPower.selector` |
| [endpoint-polar](../../standalone/llt-graphs/checks/endpoint-polar-axioms.lean) | [List](../../standalone/llt-graphs/evidence/endpoint-polar-modules.list) | `Polar.resolvent`, `Differences.expansion`, `Differences.character` |
| [endpoint-euler](../../standalone/llt-graphs/checks/endpoint-euler-axioms.lean) | [List](../../standalone/llt-graphs/evidence/endpoint-euler-modules.list) | `Series.distinct`, `Series.reconstruct` |
| [orthogonal-core](../../standalone/llt-graphs/checks/orthogonal-core-axioms.lean) | [List](../../standalone/llt-graphs/evidence/orthogonal-core-modules.list) | `Difference.identity`, `Koszul.homotopy`, `Krylov.pencil_cyclic` |
| [orthogonal-period](../../standalone/llt-graphs/checks/orthogonal-period-axioms.lean) | [List](../../standalone/llt-graphs/evidence/orthogonal-period-modules.list) | `Periodic.Strip.lift`, `Overlap.remaining_depth`, `Periodic.Pair.lift_other` |

The checks print theorem statements and their axiom dependencies. Hypotheses
are part of the statements. The axiom lists alone do not record them.

## Examples

From the [Lean project](../../standalone/llt-graphs/), run

~~~sh
python3 examples/endpoint_fusion.py
python3 examples/endpoint_switches.py 4
python3 examples/endpoint_series.py
python3 examples/endpoint_series_check.py
python3 examples/orthogonal_jets.py
~~~

The last command is for the supplement. Matrix ranks in the incidence and fusion tests are taken modulo 1000003.
