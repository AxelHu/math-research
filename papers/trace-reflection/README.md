<!-- 182 algebra -->
# Vanishing and reflection for transverse layers of the rank-two Jacobian scheme

Preprint #182 by AxelHu, with Codex. [Paper](paper.pdf) · [TeX source](paper.tex) · [Coefficient and matrix checks](../../tools/check_trace_reflection.py) · [Modular rank verifier](../../tools/check_nonic_rank.cpp) · [Binary rank verifier](../../tools/check_nonic_rank_binary.py)

For $k\ge3$ ternary forms of common degree $D$, use the coefficient ideal of all three by three minors of their full Jacobian, over an algebraically closed field of characteristic zero. Take a general point of the component $gP(h_0,h_1)$ with $\deg g=e\ge1$, $\deg h_i=d\ge1$ and binary outer degree $s\ge2$.

Write $C=V(g)$, $G=(e-1)(e-2)/2$, $L=\mathcal O_C(2d+e)$ and $b=e(2d+3)$. The paper computes the transverse dimensions

$$
H_q=[z^q]\,(1+2z)^G(1+z)^{b-G-q}
\qquad (0\le 2q\le b+1).
$$

The associated graded algebra agrees with the square algebra of $(C,L)$ through one further degree. For every $e=2d+7$ this last comparison proves $H_{(b+3)/2}>0$. It applies to pencils of every degree $d$.

## The nonic

For $(d,e)=(1,9)$ the comparison holds in every degree. The dimensions from degree 19 to degree 23 are respectively 843,608,752,164, 250,500,612,663, 40,667,976,672, 2,415,947,382 and 98,280. All degrees above 24 vanish.

The final transverse layer is **$H_{24}=1$**. The generic multiplicity is **$15\,771\,484\,507\,251$**. Equation (13) presents the final dimension as the corank of a map from a space of dimension 196,560 to one of dimension 20,475. The map has rank 20,474 for a general smooth plane nonic.

## Geometric argument

- Section 2 bounds the cohomological degree of $\mathcal F_q(L)=L^{(q)}(-\Delta_q)$ on the $q$-th symmetric power of a curve, where $\Delta_q$ is the reduced divisor of cycles with repetitions. First calculate on a projective bundle. Then descend by adjoining a single fixed point. The bound gives the hypotheses of the transverse lifting criterion in [preprint #178](../plane-traces/paper.pdf).
- Section 3 gives a reflection formula for $p=\deg L-2G+2-2q\le-1$. Whenever $t=G-q-p-1\ge0$, the dual of the cohomology in degree $i$ is the cohomology in degree $-p-1-i$ for $K_C^3/L$ on the $t$-th symmetric power. The proof computes a symmetric power of a two-term complex in two ways.
- Section 4 uses transverse point divisors on the reflected symmetric power. Their restriction maps give a finite presentation of the last nonic layer. The nonzero lower bound and the cutoff also use [preprint #180](../ninth-degree-traces/paper.pdf), with the component and normal tangent calculations from [preprint #174](../pencil-components/paper.pdf).
- Section 5 specializes the square algebra to the smooth curve $x^9+y^8z+yz^8=0$. The marked points are $[0:0:1]$ and $[0:1:0]$. The two additional meromorphic sections $x^8/y$ and $x^8/z$ have simple poles at the corresponding points. Dualizing equation (13) gives a matrix with two sets of quintic columns. A rank lower bound on this curve gives an upper bound on the dimension of the square algebra for a general curve by upper semicontinuity. The geometric lower bound is one.

## Reproduction

Use Python 3.10 or newer, a C++17 compiler and pdfLaTeX with Latin Modern and microtype. From the repository root run

```sh
c++ -std=c++17 -O3 tools/check_nonic_rank.cpp -o /tmp/check_nonic_rank
/tmp/check_nonic_rank
python3 -B tools/check_trace_reflection.py
python3 -B tools/check_nonic_rank_binary.py
cd papers/trace-reflection
for pass in 1 2 3
do
  pdflatex -halt-on-error -interaction=nonstopmode paper.tex
done
```

The coefficient script checks 13,090 Euler and restriction identities, including 5,950 reflection examples. In small ranks it compares the symmetric-power differential with the direct-image Koszul row on 2,960 basis vectors, using formal matrix entries. It checks cancellation of the square of the differential coefficient by coefficient. It also checks the first-boundary indices in 1,000 plane examples and recomputes the nonic dimensions, basis labels, sizes of the 63 blocks and arithmetic consequences of the augmented rank.

The C++ verifier supplies the rank calculation. Modulo 1009 it gives total relation rank 1,119,456 and total augmented rank 1,139,930. A minor that is nonzero modulo 1009 remains nonzero in characteristic zero. The paper computes the characteristic-zero relation rank independently as $2(\binom{40}{5}-98\,280)=1\,119\,456$. Subtracting this number from the modular lower bound for the augmented rank gives $20\,474$. The proof uses the characteristic-zero vanishing and comparison theorems. It requires no positive-characteristic analogue of them.

The binary script gives an independent rank bound with Python integers.
Before reducing modulo two, use the 36 square pivots to clear all square
terms in the other rows, then divide the latter rows by two. The square
pivots account for 562,032 columns with repetitions. In the remaining
columns the augmented rank is 577,898. The sum is again 1,139,930.
Either rank verifier suffices, and both Python scripts use only the
standard library.

## Verification

The [Lean library](../../formal/TraceReflection.lean) contains the following proofs.
See the [independent statements](Statement.lean) and the
[namespace audit](Audit.lean) for their scope.

- [Coefficient sum](../../formal/TraceReflection/Count.lean) proves the
  last binomial identity for the diagonal sum, checks the matrix sizes
  and evaluates the first 24 layers by kernel reduction. At the sole
  negative upper index in this sum, both the constant term and the
  natural-number convention give one.
- [Rank comparison](../../formal/TraceReflection/Minor.lean) transfers
  a nonzero minor of an integer matrix modulo any modulus to any field
  of characteristic zero. It proves the dimension formula for the
  increment modulo the relation space and the nonic corank bound.
- [Row operations](../../formal/TraceReflection/RowOperations.lean)
  proves invariance of a row span under the scalar changes and pivot
  corrections used in the binary check. It deduces the last dimension
  and the total length from the early-layer identities, survival,
  specialization inequality, base dimension and rank lower bound.

The cohomology, reflection, lifting and specialization arguments are
proved in the manuscript. The matrix generators and elimination are
checked by the independent programs above. Lean does not run these
programs or certify the specific modular pivots.

~~~sh
lake build TraceReflection
lake env lean -t0 -DwarningAsError=true papers/trace-reflection/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/trace-reflection/Audit.lean
lake env leanchecker -v TraceReflection
lake env leanchecker --fresh -v TraceReflection
~~~
