<!-- 180 algebra -->
# The last transverse degree for a plane nonic in the rank-two Jacobian scheme

Preprint #180 by AxelHu, with Codex. [Paper](paper.pdf) · [TeX source](paper.tex) · [Exact checks](../../tools/check_nonic_traces.py)

Let $k\ge3$ homogeneous ternary forms have general shape $gP(h_0,h_1)$, where $h_0,h_1$ are linear, the binary outer forms have any degree $s\ge2$, and $g$ has degree nine. Work over an algebraically closed field of characteristic zero with the coefficient ideal of all three by three minors of the full Jacobian.

The maximal ideal of the local ring of a general transverse slice has nonzero 24th power and zero 25th power. Thus the largest nonzero graded degree is exactly 24. The paper does not compute the dimensions of every layer or their sum.

## Proof outline

- Section 2 builds a nonzero determinant from 48 sections of the twisted cotangent bundle $\Omega^1_{\mathbb P^2}(7)$ evaluated at 24 points. The three conics in the proof contribute 12, 8 and 4 points.
- Section 3 constructs a polynomial solution over the even part of an exterior algebra. A single extra odd generator restores the missing section. A Koszul complex on the common curve lifts a correction that removes the only remaining pole on the plane. Products of normal functions on this family detect the 24th power on the transverse slice.
- Section 4 covers general divisors by parts of fibers of degree-27 pencils. Counting collisions in a splitting cover proves vanishing in degree 25 and above. The argument uses the classical Martens and Mumford theorems as stated in [Bajravani, Section 2](https://arxiv.org/pdf/1505.00410).

The general bounds separate the square algebra from the transverse algebra. Put $a=2d+e$, $Q=\lfloor(a+2)(a+4)/8\rfloor$ and $G=(e-1)(e-2)/2$. For $e>2d+6$ the square algebra has last degree at least $Q$. This lower bound also holds for the transverse algebra when $d=1$. For $e=2d+7$ both last degrees are at most $G-\lceil e/4\rceil-1$.

The component and normal tangent calculations come from [Pencils and nonreduced components of the rank-two Jacobian scheme](../pencil-components/paper.pdf) and [Moving curves and the generic multiplicity of ternary Jacobian components](../plane-traces/paper.pdf).

## Reproduction

With Python 3.10 or newer and pdfLaTeX with Latin Modern and microtype, run from the repository root

```sh
python3 -B tools/check_nonic_traces.py
cd papers/ninth-degree-traces
for pass in 1 2 3
do
  pdflatex -halt-on-error -interaction=nonstopmode paper.tex
done
```

The script checks 10,000 arithmetic examples and 100 collision inequalities. Two independent exact calculations test different parts of the proof.

1. On a smooth nonic containing an affine grid, integer row operations over the rationals find a 48 by 58 evaluation matrix of rank 48. Omitting the extra generator lowers its rank to 47.
2. On the Fermat nonic, six initial odd generators and the extra generator give a small explicit correction problem. The Koszul matrix has rank 1,116. The computed polynomials cancel every Taylor pole for $s=2,3,4,6$. All 25 corresponding cone equations hold as polynomial identities.

The second calculation tests the correction in a smaller exterior algebra. It is separate from the 24-point calculation and the proof for all outer degrees.

## Verification

The [Lean library](../../formal/NonicTraces.lean) contains the following proofs.
See the [independent statements](Statement.lean) and the
[namespace audit](Audit.lean) for their scope.

- [Taylor expansion](../../formal/NonicTraces/Taylor.lean) proves the
  exact cancellation for a monomial of arbitrary degree in a commutative
  ring under the displayed vanishing and divisibility relations. It
  specializes this result to each coordinate of the binary Veronese map.
- [Collisions](../../formal/NonicTraces/Collision.lean) proves the weight
  identity for a subset of sheets, the strict inequality at the plane
  cutoff for every integer $e\ge 9$, and the margin of nine for the nonic.
  The geometric application has $e=2d+7$.

The interpolation, construction of the exterior algebra solution and
its correction, existence of the pencil and interpretation of the
weights on the splitting curve are proved in the manuscript.

~~~sh
lake build NonicTraces
lake env lean -t0 -DwarningAsError=true papers/ninth-degree-traces/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/ninth-degree-traces/Audit.lean
lake env leanchecker -v NonicTraces
lake env leanchecker --fresh -v NonicTraces
~~~
