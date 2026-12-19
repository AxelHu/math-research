<!-- 196 algebra -->
# The last transverse layer for plane curves via line arrangements

AxelHu, with Codex · Preprint #196 · 20 December 2026

[Paper](paper.pdf) · [TeX source](paper.tex) · [Independent small checks](../../tools/check_line_arrangements.py)

For a general smooth plane curve of odd degree `e ≥ 5`, put `m = 2e − 7` and `Q = (e − 1)(e − 3)/2`. The symmetric sections of degree `m` in each variable, vanishing twice on every pairwise diagonal, have dimension one at `Q` variables and vanish above `Q`. The generator is a determinant of evaluation of the twisted cotangent bundle on the plane.

## Scope

- Theorem 1 and Corollary 2 hold over algebraically closed fields of any characteristic. In characteristic two the algebraic interpretation uses the determinant quotient of [#188](../binary-transverse/paper.pdf).
- In characteristic zero, Theorem 3 determines the full transverse Hilbert function for ternary Jacobian components with inner degree `d ≥ 1`, common degree `e = 2d + 7`, outer degree at least two and at least three outputs. This uses the component, transverse and comparison results of [#174](../pencil-components/paper.pdf), [#178](../plane-traces/paper.pdf) and [#182](../trace-reflection/paper.pdf).
- In the two smaller degrees five and seven, the characteristic-zero square algebra has length 62 and 2,267,902 respectively. The Jacobian application starts in degree nine.

## How the proof works

At a union of lines, insert the maximum possible number of intersection points in a nonzero section. Record each unused node as an edge. Proposition 6 converts double vanishing into degree bounds and an edge exchange rule. Lemma 4 forces adjacent degree-two vertices. Removing them proves Theorem 5, which forces nonvanishing on a fixed evaluation. This bounds the dimension by one. The determinant construction realizes that evaluation. Proposition 7 gives the complementary-subset independence argument, and Corollary 8 simplifies the multiplicity to a Fibonacci or Lucas term with a finite correction.

## Verification

The [Lean library](../../formal/LineArrangementCutoff.lean) proves the full graph statement in Theorem 5 and the square-zero product argument in Proposition 7. See the [standalone statements](Statement.lean) and [namespace audit](Audit.lean).

- The [graph hypotheses](../../formal/LineArrangementCutoff/Graph.lean) prescribe a simple graph by its finite neighbor sets, the corrected degree sum and bounds, and one permitted edge exchange toward each missing target of a low vertex.
- The [first maximization](../../formal/LineArrangementCutoff/Exchange.lean) and [fixed-target argument](../../formal/LineArrangementCutoff/Adjacent.lean) prove the existence of adjacent low vertices, even without the parity hypothesis.
- [Reattachment](../../formal/LineArrangementCutoff/Pair.lean), [degree identities](../../formal/LineArrangementCutoff/Cut.lean) and [reduction](../../formal/LineArrangementCutoff/Reduce.lean) preserve the exchange hypotheses after deleting a pair. [All pairs](../../formal/LineArrangementCutoff/AllPairs.lean) and [support](../../formal/LineArrangementCutoff/Support.lean) give zero labels and membership of every prescribed star with matched leaves.
- [Complementary products](../../formal/LineArrangementCutoff/Products.lean) prove linear independence, the binomial dimension bound and the cutoff criterion in a commutative algebra over a field.

The passage from sections on lines to the graph hypotheses, specialization, determinant evaluation, geometric comparison and length formulas are proved in the paper.

~~~sh
lake build LineArrangementCutoff
lake env lean -t0 -DwarningAsError=true papers/line-arrangement-cutoff/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/line-arrangement-cutoff/Audit.lean
lake env leanchecker -v LineArrangementCutoff
lake env leanchecker --fresh -v LineArrangementCutoff
~~~

## Reproduction

The proof is independent of computation. For a direct check, run the following at the repository root with Python 3.10 or later.

```sh
python3 tools/check_line_arrangements.py
```

The script uses only the standard library. For three, five and seven vertices it enumerates graphs satisfying the degree bounds and iteratively removes graphs with no permitted exchange for some target. For zero labels it first removes one prescribed star with matched leaves. In every case the remaining set is empty. The check also compares the Hilbert coefficients and the two recurrence sums at degrees five through thirteen.

Build the paper by running `pdflatex -halt-on-error paper.tex` in this directory until the references settle.
