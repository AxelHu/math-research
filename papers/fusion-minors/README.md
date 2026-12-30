<!-- 358 algebra -->
# Extreme minors and simultaneous bases in two-point fusion

[PDF, 8 pages](paper.pdf) · [TeX](paper.tex) · [Sections](fusion-minors/) · [Lean](../../standalone/llt-graphs/formal/CommutingLifts/FusionMinorsEliminate.lean)

Multiplication by extreme solid minors preserves the terminal distance
matrix after the corresponding shift in every rank. This yields a
prime-divisor proof for the pentagon. For a different proof of the
basis theorem in all ranks see [the Cartier argument](../fusion-cartier/).

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

Lean verifies the metric updates and their elimination law, the band,
detour and grid shifts, a Taylor-degree test on the generic chart and
uncrossing with one prescribed diagonal. The chart identification,
global divisibility and final induction are paper arguments.

[Build and replay](../../standalone/llt-graphs/) · 9 modules in the lists below · 40 axiom queries

| Check file | Replay | Selected declarations |
| --- | --- | --- |
| [mp-balls](../../standalone/llt-graphs/checks/mp-balls-axioms.lean) | [List](../../standalone/llt-graphs/evidence/mp-balls-modules.list) | `Balls.exchange`, `Balls.run_symm`, `Balls.endpoint` |
| [mp-band](../../standalone/llt-graphs/checks/mp-band-axioms.lean) | [List](../../standalone/llt-graphs/evidence/mp-band-modules.list) | `Grid.Highest.saturates`, `Grid.Highest.earlier`, `Grid.shift_root` |
| [mp-uncross](../../standalone/llt-graphs/checks/mp-uncross-axioms.lean) | [List](../../standalone/llt-graphs/evidence/mp-uncross-modules.list) | `Chart.reverse_monomial`, `Polygon.sides`, `Polygon.uncross` |

The checks print theorem statements and their axiom dependencies. Hypotheses
are part of the statements. The axiom lists alone do not record them.

## Examples

From the [Lean project](../../standalone/llt-graphs/), run

~~~sh
python3 examples/fusion_minors.py 12
~~~
