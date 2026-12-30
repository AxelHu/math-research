<!-- 371 algebra -->
# Three-colour deletion and a basis at colliding roots

[PDF, 11 pages](paper.pdf) · [TeX](paper.tex) · [Sections](three-lane/) · [Lean](../../standalone/llt-graphs/formal/CommutingLifts/ThreeLaneLex.lean)

For a chain of monic polynomials with cubic roots and at most
one long row, two suffix bounds determine an integral basis even
at collisions. The application gives three-factor balanced fusion
with second row of length at most three.

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

Lean checks the three-colour support and capacity tests, the count
for finite branching, the leading-coefficient and cubic elimination
steps with their stated inputs, and the translation and lexicographic
arguments. The general norm, propagation, global basis and fusion
theorem are paper arguments. See Section 8.

[Build and replay](../../standalone/llt-graphs/) · 9 modules in the lists below · 19 axiom queries

| Check file | Replay | Selected declarations |
| --- | --- | --- |
| [tl-all](../../standalone/llt-graphs/checks/tl-all-axioms.lean) | [List](../../standalone/llt-graphs/evidence/tl-all-modules.list) | `Roots.support_iff`, `Step.kill_down`, `Step.lower_iff` |

The checks print theorem statements and their axiom dependencies. Hypotheses
are part of the statements. The axiom lists alone do not record them.

## Examples

From the [Lean project](../../standalone/llt-graphs/), run

~~~sh
python3 examples/three_lane.py --until 10 --direct 7 --large
~~~
