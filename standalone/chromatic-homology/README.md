# Chromatic cohomology and Lie homology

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

## Graph colourings, current algebras and multigraded torsion

- [374 · Three-colourings of prisms and nonfree modules on reduced arc spaces](../../papers/prism-arcs/)
- [375 · The top degrees of first chromatic cohomology](../../papers/chromatic-slice/)
- [376 · Chromatic cohomology and current Lie algebras](../../papers/chromatic-tail/)
- [377 · Integral adjoint homology of partially commutative Lie algebras](../../papers/graph-adjoint/)

From this project directory, after `lake build CommutingLifts`, run

~~~sh
set -e
for name in pa-four pa-model pa-torsion cs-complete ct-complete cl-complete cl-currents cl-recovery; do
    lake env lean "checks/$name-axioms.lean"
    xargs -r -n 3 lake env leanchecker -v < "evidence/$name-modules.list"
done
~~~

Each paper links to its own check files, its example commands and a description
of which arguments are formalized. To typeset a paper, run `pdflatex paper.tex`
three times in its directory.
