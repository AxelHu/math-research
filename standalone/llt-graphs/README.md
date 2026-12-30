# LLT polynomials, Macdonald cumulants and fusion products

[Common graph expansions](../../papers/common-graphs/) · [The modular defect](../../papers/modular-defect/)

[Row and column cumulants](../../papers/bicumulants/) · [Matroid quotients](../../papers/matroid-tests/)

This project uses **Lean 4.37.1** and the Mathlib revision in
[lake-manifest.json](lake-manifest.json). Run these commands here,
separately from the Lean 4.29 project at the repository root.

~~~sh
lake exe cache get
lake build CommutingLifts
lake env lean checks/TwoRow.lean
lake env lean checks/md-exact-axioms.lean
~~~

To replay the two sets of new modules with their imports available, run

~~~sh
xargs -n 3 lake env leanchecker -v < evidence/two-modules.list
xargs -n 3 lake env leanchecker -v < evidence/md-exact-modules.list
~~~

The first list has 67 modules and the second has 62. The first two papers also use 314 supporting modules from [LLT positivity](../../publications/2612.09825/)
and [pairwise reconstruction](../../publications/2612.09835/). The two checks print
the statements and axiom dependencies of 19 and 32 selected declarations.
These use only the standard axioms propext, Classical.choice and Quot.sound.
The articles describe additional results proved on paper. Each article's
verification section identifies the boundary.

## Papers 349 and 350

After building the same project, run the following commands in this directory.

~~~sh
set -e
for check in checks/bi-*-axioms.lean checks/mt-*-axioms.lean; do
    lake env lean "$check"
done
for list in evidence/bi-*-modules.list evidence/mt-*-modules.list; do
    xargs -n 3 lake env leanchecker -v < "$list"
done
~~~

The bi lists name 77 modules for paper 349 and its checks contain 62 axiom
queries. The mt lists name 104 modules for paper 350 and its checks contain
100 queries. The two sets share earlier dependencies. An axiom report does
not record hypotheses supplied as theorem arguments. Read the types printed by
the checks, in particular the dimension input for paper 349.

## Finite examples

These scripts use the Python 3.10+ standard library. Run from this directory.
Some exhaustive enumerations take several minutes.

~~~sh
python3 examples/bicumulants.py 8
python3 examples/bicumulant_degrees.py
python3 examples/bicumulant_tiles.py
python3 examples/bicumulant_hooks.py 8
python3 examples/bicumulant_tails.py 6
python3 examples/matroid_tests.py
python3 examples/matroid_mixed.py
python3 examples/matroid_relative.py
~~~

To typeset either manuscript, run `pdflatex paper.tex` three times in its
paper directory. Keep the adjacent directory of sections in place.

## Balanced fusion and the two-factor rule

- [351 · Balanced fusion products and LLT polynomials](../../papers/fusion/)
- [352 · A positive rule for graded Littlewood–Richardson coefficients in two-factor fusion](../../papers/fusion-characters/)

From this project directory, after `lake build CommutingLifts`, run

~~~sh
set -e
for name in bf-strip fc-shuffle fc-heights fc-delete fc-forestrec; do
    lake env lean "checks/$name-axioms.lean"
    xargs -r -n 3 lake env leanchecker -v < "evidence/$name-modules.list"
done
~~~

Each paper links to its own check files, its example commands and a description
of which arguments are formalized. To typeset a paper, run `pdflatex paper.tex`
three times in its directory.

## Truncated Weyl modules and balanced fusion

- [353 · The first two truncations of local Weyl modules in type A](../../papers/truncated-flags/)
- [354 · Truncated Weyl modules and ordered matchings in type A](../../papers/paired-flags/)
- [355 · Three colours and the PBW filtration for truncated Weyl modules of type A₂](../../papers/peterson-jets/)
- [356 · Balanced fusion at the two ends of type A](../../papers/endpoint-fusion/)

From this project directory, after `lake build CommutingLifts`, run

~~~sh
set -e
for name in truncated-detection paired-match column-endpoint peterson-bounds endpoint-loss endpoint-marked endpoint-polar endpoint-euler orthogonal-core orthogonal-period; do
    lake env lean "checks/$name-axioms.lean"
    xargs -r -n 3 lake env leanchecker -v < "evidence/$name-modules.list"
done
~~~

Each paper links to its own check files, its example commands and a description
of which arguments are formalized. To typeset a paper, run `pdflatex paper.tex`
three times in its directory.

## Simultaneous bases for two-point fusion

- [357 · Simultaneous bases for two-point fusion and powers of differences on an annulus](../../papers/fusion-bases/)
- [358 · Extreme minors and simultaneous bases in two-point fusion](../../papers/fusion-minors/)
- [359 · Simultaneous bases for two-point fusion in types A and C](../../papers/fusion-cartier/)

From this project directory, after `lake build CommutingLifts`, run

~~~sh
set -e
for name in sb-evaluation sb-fibers sb-strings sb-winding mp-balls mp-band mp-uncross ct-newton ct-polar ct-trace ct-transfer; do
    lake env lean "checks/$name-axioms.lean"
    xargs -r -n 3 lake env leanchecker -v < "evidence/$name-modules.list"
done
~~~

Each paper links to its own check files, its example commands and a description
of which arguments are formalized. To typeset a paper, run `pdflatex paper.tex`
three times in its directory.

## Extremal degrees, Springer quotients and cuts

- [360 · Extremal degrees in truncated Weyl modules, fusion and LLT polynomials](../../papers/jet-top/)
- [361 · One degree below the fusion bound](../../papers/jet-next/)
- [362 · A Springer quotient and cut formulas for truncated Weyl modules](../../papers/springer-cuts/)
- [363 · Propagation through unit cuts in the balanced fusion problem](../../papers/unit-cuts/)
- [364 · A wall exact sequence for truncated Weyl modules](../../papers/cut-walls/)

From this project directory, after `lake build CommutingLifts`, run

~~~sh
set -e
for name in jt-detection jt-matching jt-newton nt-lift nt-pieri nt-triple sp-packing sp-prefix sp-select uc-artin uc-grid uc-readout wl-basis wl-shear; do
    lake env lean "checks/$name-axioms.lean"
    xargs -r -n 3 lake env leanchecker -v < "evidence/$name-modules.list"
done
~~~

Each paper links to its own check files, its example commands and a description
of which arguments are formalized. To typeset a paper, run `pdflatex paper.tex`
three times in its directory.

## Matrix powers, wheel polynomials and two crossings

- [365 · A wheel polynomial for balanced LLT coefficients and matrix powers](../../papers/wheel-bound/)
- [366 · Multiplicities of matrix-power schemes from planar matchings](../../papers/orbital-web/)
- [367 · Two open paths in matrix-power quotients and balanced fusion](../../papers/double-pass/)
- [368 · Balanced fusion through two crossings with arbitrary gaps](../../papers/tied-blocks/)

From this project directory, after `lake build CommutingLifts`, run

~~~sh
set -e
for name in wh-grid wh-poles nw-moves nw-rank tw-count tw-map tw-pres tw-shift tb-flag tb-rest; do
    lake env lean "checks/$name-axioms.lean"
    xargs -r -n 3 lake env leanchecker -v < "evidence/$name-modules.list"
done
~~~

Each paper links to its own check files, its example commands and a description
of which arguments are formalized. To typeset a paper, run `pdflatex paper.tex`
three times in its directory.

## Triangular matrix powers and two marked eigenlines

- [369 · Triangular matrix powers and balanced fusion through width 2r+1](../../papers/power-bridge/)
- [370 · Two marked eigenlines and balanced fusion through width 2r+2](../../papers/double-mark/)

From this project directory, after `lake build CommutingLifts`, run

~~~sh
set -e
for name in qm-corner qm-lines dm-core dm-rel; do
    lake env lean "checks/$name-axioms.lean"
    xargs -r -n 3 lake env leanchecker -v < "evidence/$name-modules.list"
done
~~~

Each paper links to its own check files, its example commands and a description
of which arguments are formalized. To typeset a paper, run `pdflatex paper.tex`
three times in its directory.

## Deletion bases, graph powers and collision determinants

- [371 · Three-colour deletion and a basis at colliding roots](../../papers/three-lane/)
- [372 · Powers of differences and Cox rings of intersection points](../../papers/graphic-cuts/)
- [373 · Deletion words, collision determinants and balanced fusion](../../papers/word-boards/)

From this project directory, after `lake build CommutingLifts`, run

~~~sh
set -e
for name in tl-all gc-all gc-grid gc-packs wb-quadratic; do
    lake env lean "checks/$name-axioms.lean"
    xargs -r -n 3 lake env leanchecker -v < "evidence/$name-modules.list"
done
~~~

Each paper links to its own check files, its example commands and a description
of which arguments are formalized. To typeset a paper, run `pdflatex paper.tex`
three times in its directory.

## Pair filtrations and ribbon squares

- [384 · Triangle tests and common graph expansions for LLT polynomials](../../papers/filtered-triangles/)
- [385 · The LLT filtration of a ribbon square and divisors of cumulants](../../papers/ribbon-filtration/)

From this project directory, after `lake build CommutingLifts`, run

~~~sh
set -e
for name in ft-local rf-swap; do
    lake env lean "checks/$name-axioms.lean"
    xargs -r -n 3 lake env leanchecker -v < "evidence/$name-modules.list"
done
~~~

Each paper links to its own check files, its example commands and a description
of which arguments are formalized. To typeset a paper, run `pdflatex paper.tex`
three times in its directory.
