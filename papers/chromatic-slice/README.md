<!-- 375 algebra -->
# The top degrees of first chromatic cohomology

[PDF, 17 pages](paper.pdf) · [TeX](paper.tex) · [Sections](chromatic-slice/) · [Lean](../../standalone/chromatic-homology/formal/CommutingLifts/ChromaticSliceHigher.lean)

Above a graph-dependent threshold only two internal degrees can
contribute to first cohomology for a truncated polynomial ring of
length at least four. Triangles, matchings and binary boundary maps
give the formulas.

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

Lean starts with the integral deficit matrix of Section 3. It proves
the higher cases strictly above the first degree in (1.1), including
the exceptional binary coordinates. The identification of the matrix,
the critical degree itself, the examples and the all-degree formulas
are proved in the paper.

[Build and replay](../../standalone/chromatic-homology/) · 20 modules in the lists below · 47 axiom queries

| Check file | Replay | Selected declarations |
| --- | --- | --- |
| [cs-complete](../../standalone/chromatic-homology/checks/cs-complete-axioms.lean) | [List](../../standalone/chromatic-homology/evidence/cs-complete-modules.list) | `CommutingLifts.ChromaticSlice.Relations.star`, `CommutingLifts.ChromaticSlice.Relations.zero3`, `CommutingLifts.ChromaticSlice.higher_cases` |

The checks print theorem statements and their axiom dependencies. Hypotheses
are part of the statements. The axiom lists alone do not record them.

## Examples

From the [Lean project](../../standalone/chromatic-homology/), run

~~~sh
python3 examples/chromatic_slice.py --matrices matrices
(cd matrices && python3 ../examples/matrix_cross_check.py)
~~~

The optional second command checks the nine integer matrices with SymPy 1.14.0.
