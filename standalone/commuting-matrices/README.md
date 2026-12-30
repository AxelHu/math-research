# Commuting matrices and modules over local rings

Use the pinned Lean 4.37.1 and Mathlib revision in this directory.
It is a separate Lake project from the one at the repository root.

~~~sh
lake exe cache get
lake build CommutingLifts
~~~

The commands below check specific statements and replay named modules.
The reported axioms are drawn from propext, Classical.choice and Quot.sound.
Read the printed hypotheses as well as the axiom lists. Each paper specifies
where ordinary proofs supply inputs.

## Lifting, interpolation and character degrees

- [381 · Lifting partially commuting matrices modulo the square of a prime](../../papers/graphs/)
- [382 · Character degrees and class sizes over local rings of residue characteristic two](../../papers/comparison/)
- [383 · Interpolation on plane polygraphs and the three-matrix theorem over rings](../../papers/incidence/)

From this project directory, after `lake build CommutingLifts`, run

~~~sh
set -e
for name in six-edges forests stabilizers comparison incidence; do
    lake env lean "checks/$name-axioms.lean"
    xargs -r -n 3 lake env leanchecker -v < "evidence/$name-modules.list"
done
~~~

Each paper links to its own check files, its example commands and a description
of which arguments are formalized. To typeset a paper, run `pdflatex paper.tex`
three times in its directory.

## Smoothness and first jets on a threefold

- [386 · A smoothness criterion for commuting triples and points on threefolds](../../papers/smooth/)
- [387 · First jets of points on a threefold in characteristic two](../../papers/jets/)

From this project directory, after `lake build CommutingLifts`, run

~~~sh
set -e
for name in two-ends jets; do
    lake env lean "checks/$name-axioms.lean"
    xargs -r -n 3 lake env leanchecker -v < "evidence/$name-modules.list"
done
~~~

Each paper links to its own check files, its example commands and a description
of which arguments are formalized. To typeset a paper, run `pdflatex paper.tex`
three times in its directory.
