<!-- 389 algebra -->
# Flags of points and the purity of affine Springer fibers

[PDF, 46 pages](paper.pdf) · [TeX](paper.tex) · [Sections](flags/) · [Lean](../../standalone/curve-flags/formal/CommutingLifts/FlagThresholds.lean)

For a split diagonal element with orders (2, 2, 4, 4, 6, 6)
the affine Springer fiber is impure and has odd homology.
The paper finds two separate first failures for generalized Haiman
ideals, at lengths six and nineteen. It also computes a correction
to the minimal-generator series at six.

The introduction compares [Chen's split and mixed cases](https://arxiv.org/abs/2612.45323)
and [Ercan's sign and product results](https://hexagonmath.org/2612.10144v1).
See also [one smaller multiplicity](../nested/) and
[weight defects](../defect/).

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

Lean proves the unrestricted discrete optimization of the dimension
formula after the geometric reduction of Section 2. The threshold
inequalities, including the sharp changes at six and nineteen,
are arithmetic statements in the library. The reduction, the geometry,
the Hilbert series and the purity consequences use the paper.

[Build and replay](../../standalone/curve-flags/) · 6 modules in the lists below · 17 axiom queries

| Check file | Replay | Selected declarations |
| --- | --- | --- |
| [flags](../../standalone/curve-flags/checks/flags-axioms.lean) | [List](../../standalone/curve-flags/evidence/flags-modules.list) | `Flags.closed_formula`, `Flags.component_threshold`, `Flags.divisor_threshold`, `Flags.excess_threshold` |

The checks print theorem statements and their axiom dependencies. Hypotheses
are part of the statements. The axiom lists alone do not record them.

## Examples

From the [Lean project](../../standalone/curve-flags/), run

~~~sh
python3 examples/flags.py
python3 examples/six_generators.py
~~~

The first script checks two coefficient calculations, the dimension
formula in small lengths and the rank certificate in length 22.
The second computes a six-point example by clearing denominators.
It takes the product description of the ideal as input.
