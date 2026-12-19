<!-- 200 algebra -->
# Exterior lifting and the last transverse degree of ternary Jacobian components

AxelHu, with Codex · Preprint #200 · 20 December 2026

[Paper](paper.pdf) · [TeX](paper.tex) · [Finite checks](../../tools/check_exterior_lifting.py) · [Lean statements](Statement.lean) · [Audit](Audit.lean)

## Result

For the rank-two Jacobian coefficient scheme of ternary forms, consider the component of tuples $gP(h_0,h_1)$ with inner pencil degree $d$, common factor degree $e$, binary degree $s\ge 2$ and at least three outputs. Work over an algebraically closed field of characteristic zero.

For $e>2d+6$, put $m=e+2d$ and $Q=\lfloor(m+2)(m+4)/8\rfloor$. The generic transverse local algebra has last nonzero degree $Q$. Its last layer has dimension one if $m$ is even or $m\equiv 3\pmod4$. If $m\equiv 1\pmod4$ the paper proves a lower bound of $2Q+1$ on the dimension.

The proof lifts all evaluation determinants of each eligible rank-two plane bundle to a single exterior algebra solution. It works to every exterior degree without requiring equality of all intermediate layers with the square algebra.

## Reading order

- [Pencil components](../pencil-components/paper.pdf) and [moving curves](../plane-traces/paper.pdf) give the normal tangent space, the upper bound from the square algebra and the comparison at general points.
- [Evaluation determinants](../ninth-degree-traces/paper.pdf) and [vanishing and reflection](../trace-reflection/paper.pdf) give the previous interpolation and comparison ranges.
- [Line arrangements](../line-arrangement-cutoff/paper.pdf) and [double diagonal sections](../plane-diagonals/paper.pdf) give the graph construction and the one-dimensional upper bounds.
- Sections 2 to 4 here give the lift. Section 5 combines their conclusion with the two cutoff theorems of [#198](../plane-diagonals/).

## Verification

The [Lean library](../../formal/ExteriorLifting.lean) proves the algebraic steps over general commutative rings.

- Two [contractions](../../formal/ExteriorLifting/Contractions.lean) split the [annihilator](../../formal/ExteriorLifting/Annihilator.lean) of a product of two degree-one elements. The [homogeneous variation sequence](../../formal/ExteriorLifting/Variation.lean) includes the identification of its kernel with the image of trace-zero matrices. A split pair of rows suffices without assuming a finite basis for the rest of the module.
- For [series in exterior degrees](../../formal/ExteriorLifting/Series.lean) with 2 invertible, the [first discrepancy](../../formal/ExteriorLifting/Defect.lean) of two square-zero series belongs to that annihilator. Each [correction](../../formal/ExteriorLifting/Lift.lean) fixes one coefficient and leaves all earlier coefficients unchanged. The [complete factorization](../../formal/ExteriorLifting/Factorization.lean) then follows by stabilization. Coefficient $n$ of the target series has exterior degree $2n+2$ and of each odd factor has degree $2n+1$.
- [Reciprocal coordinates](../../formal/ExteriorLifting/Jets.lean), the [action of the transition factors](../../formal/ExteriorLifting/Transport.lean) on the product, and [Veronese differentials](../../formal/ExteriorLifting/Veronese.lean) are identities of arbitrary index. The statement file uses both the defect criterion and its converse.

The paper supplies the geometric gluing by cohomology, the Jacobian and transverse-ring arguments and the application of the preceding interpolation results.

~~~sh
lake build ExteriorLifting
lake env lean -t0 -DwarningAsError=true papers/exterior-lifting/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/exterior-lifting/Audit.lean
lake env leanchecker -v ExteriorLifting
lake env leanchecker --fresh -v ExteriorLifting
~~~

## Reproduction

From this directory compile until references settle with `pdflatex -halt-on-error -interaction=nonstopmode paper.tex`. The [finite check](../../tools/check_exterior_lifting.py) needs Python 3.10 or newer and the standard library. From the repository root run

```sh
python3 -B tools/check_exterior_lifting.py
```

The first calculation verifies the exactness in Lemma 3 by integer elimination in every relevant even degree for exterior spaces of dimensions 2 through 12. The second calculation evaluates $\Omega^1(8)$ on the plane curve $x^{11}+y^{11}=z^{11}$ over $\mathbf F_{131}$. On each of 63 sets of 31 points the two-row evaluations have rank 62. Their 63 kernel lines span the full 63-dimensional space.

```text
Exterior variation sequence: 36 exact checks
F_131, x^11+y^11=z^11, Omega^1(8), q=31
63 tuples, 63 full ranks, kernel span 63
```

These checks illustrate two linear algebra steps. The geometric lifting argument and all characteristic-zero bounds are proved in the paper.
