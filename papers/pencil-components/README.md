<!-- 174 algebra -->
# Pencils and nonreduced components of the rank-two Jacobian scheme

Preprint #174 by AxelHu, with Codex. [Paper](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/PencilComponents.lean) · [Statements](Statement.lean) · [Audit](Audit.lean) · [First and second variations](../../tools/check_pencils.py) · [Higher-order lifts](../../tools/check_lifts.py)

## Abstract

Consider $k\ge3$ homogeneous forms of degree $D\ge2$ in $v\ge3$ variables over an algebraically closed field of characteristic zero. We determine all irreducible components of the scheme defined by the coefficients of the three by three Jacobian minors. A component is generically nonreduced exactly when its general tuple has a nonconstant common factor. We determine the tangent spaces and quadratic obstructions. For three variables and a general linear or quadratic common factor, the entire transverse Hilbert function is explicit and the generic multiplicity is a Fibonacci number.

## Reading the result

All variables are differentiated. The defining equations are the coefficients of the minors themselves. Passing to their radical would discard the multiplicities.

Write $M_j=\binom{v+j-1}{j}$. A component has a general tuple

$$
f=gP(h_0,h_1),\qquad \deg h_0=\deg h_1=d,\qquad \deg P=s,\qquad e=\deg g=D-ds.
$$

The complete list consists of $(d,s)=(D,1)$ and all $d\ge1,\ s\ge2,\ ds\le D$. The common factor can be constant. The two endpoint families give the coefficient-rank condition and a common linear projection, respectively.

| Quantity | General formula |
| --- | --- |
| Component dimension | $2M_d+M_e-5+k(s+1)$ |
| Tangent dimension | $2M_{d+e}+k(s+1)-4$ |
| Largest component dimension | $\max\{2M_D+2k-4, 2v+k(D+1)-4\}$ |

The dimension comparison also holds over the reals for Hausdorff dimension. The paper makes no assertion about generic multiplicities in positive characteristic or about arbitrary partial Jacobians. See [preprint #172](../quadratic-rank/paper.pdf) for the quadratic case with a prescribed subset of differentiated variables.

When $e>0$, a tangent vector extends to second order exactly when it is tangent to the reduced component. Section 4 determines the space of all quadratic relations and the first three entries of the transverse Hilbert function. Section 5 proves the full formula when $v=3$, $e\in\{1,2\}$ and $s\ge2$, for any $k\ge3$ and $d\ge1$. With $L=e(2d+e)$ and $F_0=0,F_1=1$ in the Fibonacci sequence,

$$
H_q=\binom{L+2-q}{q},\qquad \text{generic multiplicity}=F_{L+3}.
$$

The Hilbert entries vanish for $2q>L+2$. For instance the three components of four ternary cubics have dimensions $24,18,16$. The third has tangent dimension $20$, transverse Hilbert function $(1,4,3)$ and multiplicity $8$.

## Verification

[The dimension comparison](../../formal/PencilComponents/Dimensions.lean)
takes the dimensions in the table as inputs. It proves that the interior
cases lie strictly below the chord joining the endpoints, obtains the
maximum and detects the tangent gap by $e>0$. The
[Hilbert sum](../../formal/PencilComponents/Hilbert.lean) deduces
the Fibonacci formula and the last nonzero index from the stated entries.

For $(v,d,e)=(3,1,1)$ the library constructs the entire eight-dimensional
transverse model. The [square of a cubic](../../formal/PencilComponents/Binary.lean)
has seven coefficients. The [quotient by their ideal](../../formal/PencilComponents/Coefficients.lean)
has dimension eight over any field of characteristic different from two.
[Explicit inverse maps](../../formal/PencilComponents/Quotient.lean)
give a basis $1,a,b,c,d',ac,ad',bd'$. Even over a commutative base
ring the normalized equations give a free module of rank eight.
The identification of these equations with the transverse geometry,
the component classification and the general lifting results are
proved in the paper.

From the repository root run

~~~sh
lake build PencilComponents
lake env lean -t0 -DwarningAsError=true papers/pencil-components/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/pencil-components/Audit.lean
lake env leanchecker -v --fresh PencilComponents
~~~

## Reproduction

From the repository root, use Python 3.9 or later with the standard library and assertions enabled.

~~~sh
python3 -B tools/check_pencils.py
python3 -B tools/check_lifts.py
~~~

The first script starts with the actual minor coefficients, computes their derivative and kernel, and projects the quadratic terms modulo the derivative image. A reported upper bound on the third Hilbert entry uses products of the quadratic relations. The second script independently solves for polynomial lifts over the finite graded algebra, verifies its Hilbert function by exact elimination, and substitutes the lifted tuples into the Veronese cone equations and the original Jacobian determinant.

| $v=3,\ k=3,\ s=2$ | Hilbert function of the tested algebra | Length |
| --- | --- | --- |
| $d=1,\ e=1$ | $(1,4,3)$ | 8 |
| $d=2,\ e=1$ | $(1,6,10,4)$ | 21 |
| $d=3,\ e=1$ | $(1,8,21,20,5)$ | 55 |
| $d=1,\ e=2$ | $(1,9,28,35,15,1)$ | 89 |

These are finite exact-arithmetic checks. The general statements, genericity and identification of the local rings are proved in the paper.

In this paper's directory compile with pdfLaTeX and Latin Modern. Three runs resolve the references and bookmarks.

~~~sh
export SOURCE_DATE_EPOCH=1797638400 TZ=UTC
for run in 1 2 3
do
  pdflatex -halt-on-error -interaction=nonstopmode paper.tex
done
~~~
