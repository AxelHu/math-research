<!-- 204 algebra -->
# Symmetric matrices and the top double diagonal space on plane curves

Preprint 204 by AxelHu, with Codex. [Paper](paper.pdf) and [TeX source](paper.tex).

## Result

Over an algebraically closed field of characteristic zero let $C$ be a general smooth plane curve of degree $e\ge t+3$, where $t\ge 2$ is even. Put $m=2t-3$ and $q=(t^2-2)/2$. The symmetric degree-$m$ sections on $C^q$ with double zeros on every pairwise diagonal have dimension

$$
3\binom{t/2+3}{4}.
$$

The proof uses restrictions to two lines in an arrangement, a 48 by 48 minor for the initial case, the cokernel of a symmetric matrix, and evaluation determinants of plane bundles constructed from a line and a pencil of quadratics. Sections 2 to 6 contain the proof for plane curves.

For the rank-two ternary Jacobian coefficient scheme take $m=e+2d$, where $d$ is the degree of the inner pencil and $e>2d+6$ is the degree of the common factor. The preceding [exterior lifting theorem](../exterior-lifting/paper.pdf) gives the last nonzero transverse degree and realizes all the determinants used here. The dimension above gives the last missing case, $m\equiv 1\pmod4$. For example, $(e,d)=(11,1)$ has last degree 31 and last dimension 105.

The other inputs are the [component description](../pencil-components/paper.pdf), [normal tangent and square algebra comparison](../plane-traces/paper.pdf), [line arrangement support lemma](../line-arrangement-cutoff/paper.pdf) and [clique method](../plane-diagonals/paper.pdf).

## Verification

Compile the paper from this directory with two runs of `pdflatex -halt-on-error -interaction=nonstopmode paper.tex`. The two scripts below require only Python 3.10 or newer and its standard library. Run from the repository root.

```sh
python3 -B tools/check_even_cotangent.py
python3 -B tools/check_cotangent_eleven.py
```

The [first script](../../tools/check_even_cotangent.py) checks the eight-line exchange paths over the rational numbers and evaluates the seven-line minor in Section 4. It reduces the necessary identities modulo 7, where all node denominators and all coefficients used as divisors remain units.

```text
First factors on path A -1/5 -1/5 1/10 -1/4 5/4
First factors on path B -1/4 -1/4 -1/11 -1/4 4/5
Eight lines, same endpoint, quotient of path products -10/11
Seven lines, 48 by 48 minor, determinant 1 modulo 7
```

The [second script](../../tools/check_cotangent_eleven.py) is an independent example for Section 7. It computes 105 by 105 determinant evaluations on the Fermat curve of degree 11 over $\mathbf F_{1009}$, restoring the frame determinants of all marked lines. It also checks nine entries directly on the full 62 by 62 matrices. This example is optional for the proof.

```text
105 point sets, 105 plane bundles, determinant 247 mod 1009
```

## Lean coverage

The [Lean library](../../formal/EvenCotangentTop.lean) proves the finite two-line support argument and the seven-line rank certificate. It verifies the ten exchanges in the exceptional eight-line configuration, proves that the selected 48 by 48 minor has determinant one modulo seven, and derives the rank bound for systems with that reduction. At $t=6$ the two-line theorem takes the interpolation data and the unequal path products as hypotheses. The paper supplies the geometric restrictions, the open condition, the identification of the row formulas and the arguments on curves and Jacobian schemes.

See [scope and verification commands](Lean.md), [theorem statements](Statement.lean) and [axiom audit](Audit.lean). The [table check](../../tools/check_even_cotangent_tables.py) independently reconstructs the packed data.
