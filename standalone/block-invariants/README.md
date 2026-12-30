# Witt groups, cyclic marks and modular blocks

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

## Truncated polynomials, functorial equivalence and odd K-groups

- [378 · Witt lengths in the K-theory of truncated polynomial algebras](../../papers/witt-layers/)
- [379 · Cyclic marks and functorial equivalence of blocks](../../papers/marked-layers/)
- [380 · Abelian defect groups from odd algebraic K-groups](../../papers/pointed-blocks/)

From this project directory, after `lake build CommutingLifts`, run

~~~sh
set -e
for name in wt-cells wt-inverse tw-marks pt-short; do
    lake env lean "checks/$name-axioms.lean"
    xargs -r -n 3 lake env leanchecker -v < "evidence/$name-modules.list"
done
~~~

Each paper links to its own check files, its example commands and a description
of which arguments are formalized. To typeset a paper, run `pdflatex paper.tex`
three times in its directory.
