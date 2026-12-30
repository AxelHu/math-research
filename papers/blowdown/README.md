<!-- 398 algebra -->
# A blowdown identity for flags and the homology of links of weighted homogeneous curves

[PDF, 21 pages](paper.pdf) · [TeX](paper.tex) · [Sections](blowdown/) · [Lean](../../standalone/curve-flags/formal/CommutingLifts/BlowdownBoundary.lean)

The defect-one correspondence gives a blowdown identity for flags.
For a torus link with one axis we treat all flag types over the
other coordinate. A recursion with two loops treats the nested
comparison with both axes present. Together with the
[torus](../torus/) and [one-axis](../meridian/) papers this gives
a proposed proof of the ORS formula for reduced plane curves
defined by weighted homogeneous polynomials with positive weights.

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

Lean proves the boundary bijection in the lattice model, the
invariant interval isomorphism, finite sums given the recurrence,
and the transition counts for the two windows. The geometric
filtration, motivic and Hall algebra arguments, categorical
recursions and link comparisons are paper proofs.

[Build and replay](../../standalone/curve-flags/) · 5 modules in the lists below · 26 axiom queries

| Check file | Replay | Selected declarations |
| --- | --- | --- |
| [blowdown](../../standalone/curve-flags/checks/blowdown-axioms.lean) | [List](../../standalone/curve-flags/evidence/blowdown-modules.list) | `Blowdown.boundaryEquiv`, `Blowdown.flagSection`, `Blowdown.ideal_formula`, `Blowdown.next_loop`, `Blowdown.empty_words` |

The checks print theorem statements and their axiom dependencies. Hypotheses
are part of the statements. The axiom lists alone do not record them.

## Examples

From the [Lean project](../../standalone/curve-flags/), run

~~~sh
python3 examples/blowdown.py
python3 examples/braid_words.py
python3 examples/two_axes.py
python3 examples/two_axes.py 6,9,5,5 3,5,2,10 5,7,2,10 2,3,3,10 2,3,5,7
~~~

The examples compare lattices, test braid words by their action on
a free group and compare recursions, cell contributions and direct
ideal counts. The word tests do not include categorical projectors.
