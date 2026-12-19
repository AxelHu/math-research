<!-- 176 algebra -->
# Elliptic traces and Lucas multiplicities for the rank-two Jacobian scheme

Preprint #176 by AxelHu, with Codex. [Paper](paper.pdf) · [TeX source](paper.tex) · [Exact checks](../../tools/check_elliptic_traces.py)

Consider the scheme defined by the coefficients of all three by three minors of the full Jacobian of a tuple of homogeneous ternary forms. Work over an algebraically closed field of characteristic zero. Along a component with general tuple $gP(h_0,h_1)$, assume $g$ is cubic, the pencil members have degree $d\ge1$, and the binary outer forms have degree $s\ge2$. There may be any number $k\ge3$ of outputs.

The generic multiplicity equals the Lucas number $\mathcal L_{6d+9}$. The graded dimensions of a transverse slice count independent subsets of a cycle with $6d+9$ vertices. The first three lengths are 1,364, 24,476 and 439,204.

## Reading guide

- Section 1 uses the tangent quotient and the quadratic obstruction from [Pencils and nonreduced components of the rank-two Jacobian scheme](../pencil-components/paper.pdf), preprint #174.
- Section 2 proves a quadratic Gröbner basis for the square relations on a genus-one curve. A separate geometric calculation checks the count, including the two-dimensional boundary in even degree. The corresponding complex section count appears in [Klevtsov and Zvonkine, equation (8)](https://arxiv.org/pdf/2105.00989).
- Section 3 proves that substituting power series in the normal coordinates for the cubic parameters preserves the associated graded algebra.
- Sections 4–6 construct the polynomial lifts and show why higher-order equations impose no further initial relations at a general point.

The square algebra calculation applies to every smooth genus-one curve with a line bundle of degree at least two. The Jacobian multiplicity statement concerns general points of the specified components. The statement about singular Weierstrass parameters in Section 2 concerns only the explicit square equations.

## Verification

The [Lean library](../../formal/EllipticTraces.lean) proves the following
parts of the argument. The [standalone statements](Statement.lean) give
their precise assumptions. An [axiom audit](Audit.lean) checks the imports.

- [Standard monomials](../../formal/EllipticTraces/Standard.lean) are finite
  subsets with the forbidden pairs from the initial ideal. The
  [enumeration](../../formal/EllipticTraces/Enumeration.lean) proves the
  deletion recurrence for these sets, identifies all coefficients with
  the cycle formula, and sums them to a Lucas number. This includes the
  even boundary and the first three lengths.
- The [Weierstrass calculations](../../formal/EllipticTraces/Weierstrass.lean)
  check the square syzygy and the two combinations giving the missing
  low pole orders, with the discriminant condition made explicit.
- [Filtered substitution](../../formal/EllipticTraces/Substitution.lean)
  proves the ideal intersection and the equality of the induced relations
  in each layer for one parameter. Its hypothesis is injectivity on
  the layers before the substitution.
- The [local chart](../../formal/EllipticTraces/Chart.lean) establishes
  the forced coordinate formula, all cone minors for the resulting
  tuple, square-zero restriction at a root, and the sign and exponent
  in the reverse chart. The identities allow nilpotents.

The geometric argument identifying the initial ideal, the construction
of the family of curves, and the lifting and transverse comparison are
proved in the manuscript. In particular the Lean count starts from
the indicated monomial ideal.

~~~sh
lake build EllipticTraces
lake env lean -t0 -DwarningAsError=true papers/elliptic-traces/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/elliptic-traces/Audit.lean
lake env leanchecker -v EllipticTraces
lake env leanchecker --fresh -v EllipticTraces
~~~

## Reproduce the checks

From the repository root, run the following commands with Python 3.10 or newer and pdfLaTeX with Latin Modern and microtype available.

```sh
python3 -B tools/check_elliptic_traces.py
cd papers/elliptic-traces
export SOURCE_DATE_EPOCH=1797638400 TZ=UTC
for pass in 1 2 3
do
  pdflatex -halt-on-error -interaction=nonstopmode paper.tex
done
```

The standard-library script compares the formula with a path recurrence and Lucas numbers through 120 vertices. It reduces 1,680 non-coprime pairs of leading terms by rational arithmetic across fifty Weierstrass examples, then counts all standard monomials in the first Jacobian example. With 15 variables the resulting Hilbert function is `[1, 15, 90, 275, 450, 378, 140, 15]`.

A separate integer elimination computes dimensions of the truncated coefficient algebras over the rationals for $z^3+x^3+y^3+\lambda xyz$. For $m=6$ and $9$ it tests all layers through the first zero with $\lambda=0,1,w_0+2w_1^2$. For $m=15$ it checks through degree four at $\lambda=0,w_0+2w_1^2$ and degree three at $\lambda=1$. The moving case uses the actual inhomogeneous equations. These samples check the algebra calculations. The proof of the lifting theorem is in the paper.
