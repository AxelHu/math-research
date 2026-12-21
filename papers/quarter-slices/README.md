<!-- 218 geometry -->
# A uniform bound below one quarter for the Assouad dimension of Gaussian slices

Preprint 218, AxelHu with Codex. [Paper](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/QuarterSlices.lean)

For the rotating 169-digit grid of [Preprint 194](../slice-oscillations/paper.pdf),
every line slice has Assouad dimension at most
$3923980509433698789/15707963042000000000 < 0.249809$.
This holds for every direction and offset. For any larger exponent the
covering constant works at all locations and scales. The argument gives
no explicit threshold beyond which the growth estimate has prefactor one.

Two omitted digits control the width of the projected strip. A single
reference row then tests every occupied row against the same short arc.
A signed chart with 232 open bands bounds the mean logarithmic cost of
the true rotation. All band endpoints have the universal cap 13.

The appendix treats the [earlier 310-band graph](../slice-oscillations/certified/paper.pdf)
separately. Its exact graph growth rate is $P^{1/83}$, approximately
3.7489501222, with an explicit upper prefactor 11. The maximizing graph
cycle need not occur on a geometric orbit.

## Exact checks

Run from the repository root with Python 3.9 or later. Only the standard
library is needed. Optimization with `-O` preserves the checks.

```sh
python3 -B -O tools/check_quarter_slices.py
python3 -B -O tools/check_quarter_graph.py
```

The [main verifier](../../tools/check_quarter_slices.py) reconstructs
the bands and compares the literal [Lean data](../../formal/QuarterSlices/Data.lean)
byte for byte. Use `--standalone` to run the arithmetic without source
files, or `--emit-lean` to write the data term to stdout. The weighted
upper sum is 3923980509433698789 and the angular lower sum is 15707963042.

The optional [appendix verifier](../../tools/check_quarter_graph.py)
reads the signed chart of Preprint 194. It accepts an explicit path to
that chart's Data.lean if the two packages are checked in different
directories. It also checks the literal [graph witnesses](../../formal/QuarterSlices/GraphData.lean)
against the 309-step recurrence in the paper. Use `--standalone` to omit
that file comparison or `--emit-lean` to print the data term. The main
verifier does not depend on the earlier chart. Use the original UTF-8
sources with LF line endings for the byte checks.

## Lean scope

The [reader statements](Statement.lean) present the main theorem and
the graph result. [Audit.lean](Audit.lean) checks every declaration
in the 16 modules, including the root. It rejects unsafe declarations,
new axioms and dependencies beyond propositional extensionality,
classical choice and quotient soundness. Compiler-generated partial
recursion helpers are reported separately. Each must have a safe total
parent and must be absent from the direct dependencies of ordinary
declarations.

- [Certificate](../../formal/QuarterSlices/Certificate.lean) and
  [Check](../../formal/QuarterSlices/Check.lean) verify the 232 intervals,
  all oriented row tests, power witnesses and rational angular bounds
  by kernel reduction. [Angles](../../formal/QuarterSlices/Angles.lean)
  and [Mean](../../formal/QuarterSlices/Mean.lean) give the real
  logarithmic estimate from those integer inequalities.
- [Rows](../../formal/QuarterSlices/Rows.lean) and
  [Digits](../../formal/QuarterSlices/Digits.lean) bound actual hits by a
  common reference row. They use the first two omitted digits, both signs
  of the slope and both choices of dominant coordinate.
- [Frequencies](../../formal/QuarterSlices/Frequencies.lean) and
  [Orbit](../../formal/QuarterSlices/Orbit.lean) sum uniform lower bounds
  for the saving over the cap 13 on four copies of the open chart. The
  angular input is the continuous rotation theorem of Preprint 194.
  The proof takes no saving at cuts.
- [Estimates](../../formal/QuarterSlices/Estimates.lean) and
  [Main](../../formal/QuarterSlices/Main.lean) prove the counts,
  the quantitative two-scale covers and Hausdorff conclusions.
  The Assouad dimension is expressed as the infimum of the explicitly
  defined nonempty set of admissible covering exponents.
- [Graph](../../formal/QuarterSlices/Graph.lean),
  [GraphCheck](../../formal/QuarterSlices/GraphCheck.lean) and
  [Appendix](../../formal/QuarterSlices/Appendix.lean) use the actual
  signed chart of Preprint 194. A successor is named by an integer unit
  interval common to its band and the previous enclosure, in chart units.
  Such an interval exists exactly for positive-length overlap because
  the endpoints are integers. The compressed potentials pass the edge
  inequalities directly. The proof includes the 83-step cycle, the
  optimal graph rate and the explicit growth bound for geometric slices.

The arithmetic scripts provide independent reconstructions. The Lean
proofs read the literal data and require no Python execution or external
decision procedure. The proof term establishes the inequalities without
requiring the partition-generation or potential-search algorithms to be
optimal.

[Addendum on extremal slices](README-extremal.md) · [Finite checks](../../tools/check_extremal_slices.py)

## Verification

With the repository's locked Lean toolchain, run at the repository root.

```sh
lake build QuarterSlices
lake env lean -t0 -j1 -DwarningAsError=true papers/quarter-slices/Statement.lean
lake env lean -t0 -j1 -DwarningAsError=true papers/quarter-slices/Audit.lean
```

To replay all new modules explicitly in the kernel checker, use the
following shell loop after building them.

```sh
set -- QuarterSlices
for f in formal/QuarterSlices/*.lean
do
  name=$(basename "$f" .lean)
  set -- "$@" "QuarterSlices.$name"
done
lake env leanchecker -v "$@"
```
