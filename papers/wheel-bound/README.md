<!-- 365 algebra -->
# A wheel polynomial for balanced LLT coefficients and matrix powers

[PDF, 10 pages](paper.pdf) · [TeX](paper.tex) · [Sections](wheel-bound/) · [Lean](../../standalone/llt-graphs/formal/CommutingLifts/WheelBoundTransport.lean)

A common numerator extracts the balanced LLT coefficients at every
column height. A wheel condition and a bound on poles give a test
for equality with the matrix-power Hilbert numerator. The resulting
criterion concerns stable multiplicity spaces.

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

Lean treats the ordinary wheel using the combinatorial Nullstellensatz,
the two-variable Hecke identities, Taylor cancellation, the pole count
after the indicated sum bound and the transport identities. The passage
to the geometric wheel, the matrix presentation and the applications
to fusion use the paper. The finite certificates use the scripts.

[Build and replay](../../standalone/llt-graphs/) · 6 modules in the lists below · 28 axiom queries

| Check file | Replay | Selected declarations |
| --- | --- | --- |
| [wh-grid](../../standalone/llt-graphs/checks/wh-grid-axioms.lean) | [List](../../standalone/llt-graphs/evidence/wh-grid-modules.list) | `Load.below`, `Grid.Wheel.determine`, `Hecke.anti` |
| [wh-poles](../../standalone/llt-graphs/checks/wh-poles-axioms.lean) | [List](../../standalone/llt-graphs/evidence/wh-poles-modules.list) | `Taylor.split`, `Poles.lower`, `Transport.grouped` |

The checks print theorem statements and their axiom dependencies. Hypotheses
are part of the statements. The axiom lists alone do not record them.

## Examples

From the [Lean project](../../standalone/llt-graphs/), run

~~~sh
python3 examples/wheel_leads.py
python3 examples/wheel_readout.py
~~~
