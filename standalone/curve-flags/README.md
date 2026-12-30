# Flags of points, Hilbert and Quot schemes, and plane curves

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

## Generalized Haiman ideals and affine Springer fibers

- [388 · Generalized Haiman ideals with one smaller multiplicity](../../papers/nested/)
- [389 · Flags of points and the purity of affine Springer fibers](../../papers/flags/)
- [390 · Weights on affine Springer fibers and punctual Hilbert schemes](../../papers/defect/)

From this project directory, after `lake build CommutingLifts`, run

~~~sh
set -e
for name in nested-basis flags defect; do
    lake env lean "checks/$name-axioms.lean"
    xargs -r -n 3 lake env leanchecker -v < "evidence/$name-modules.list"
done
~~~

Each paper links to its own check files, its example commands and a description
of which arguments are formalized. To typeset a paper, run `pdflatex paper.tex`
three times in its directory.

## Hilb versus Quot and the ORS formula for torus links

- [391 · Hilb versus Quot for curves with smooth branches](../../papers/shift/)
- [392 · Parabolic Hilb versus Quot and torus links](../../papers/parabolic/)
- [393 · Hilb versus Quot and the ORS formula for torus links](../../papers/torus/)

From this project directory, after `lake build CommutingLifts`, run

~~~sh
set -e
for name in shift parabolic torus; do
    lake env lean "checks/$name-axioms.lean"
    xargs -r -n 3 lake env leanchecker -v < "evidence/$name-modules.list"
done
~~~

Each paper links to its own check files, its example commands and a description
of which arguments are formalized. To typeset a paper, run `pdflatex paper.tex`
three times in its directory.

## Cyclic vectors, ordered slopes and rectangular Kostka polynomials

- [394 · Cyclic vectors and the Hilb-vs-Quot comparison for plane branches](../../papers/cyclic/)
- [395 · The Hilb-vs-Quot comparison and the ordered product of Newton slopes](../../papers/slopes/)
- [396 · Top components of generating lattices and rectangular Kostka polynomials](../../papers/rectangles/)

From this project directory, after `lake build CommutingLifts`, run

~~~sh
set -e
for name in cyclic slopes rectangles; do
    lake env lean "checks/$name-axioms.lean"
    xargs -r -n 3 lake env leanchecker -v < "evidence/$name-modules.list"
done
~~~

Each paper links to its own check files, its example commands and a description
of which arguments are formalized. To typeset a paper, run `pdflatex paper.tex`
three times in its directory.

## Smooth branches, blowdown and torus links with axes

- [397 · Adjoining a smooth branch and the homology of torus links with an axis](../../papers/meridian/)
- [398 · A blowdown identity for flags and the homology of links of weighted homogeneous curves](../../papers/blowdown/)

From this project directory, after `lake build CommutingLifts`, run

~~~sh
set -e
for name in meridian blowdown; do
    lake env lean "checks/$name-axioms.lean"
    xargs -r -n 3 lake env leanchecker -v < "evidence/$name-modules.list"
done
~~~

Each paper links to its own check files, its example commands and a description
of which arguments are formalized. To typeset a paper, run `pdflatex paper.tex`
three times in its directory.
