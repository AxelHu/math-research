<!-- 172 algebra -->
# The largest components of the Jacobian rank locus for quadratic maps

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/QuadraticRank.lean) · [Independent statements](Statement.lean) · [Audit](Audit.lean) · [Finite checks](../../tools/check_quadratic_rank.py)

Given $k$ homogeneous quadrics in $b+v$ variables, differentiate only with respect to the last $v$ variables. How many coefficients must be constrained to force the resulting Jacobian to have rank at most $u<\min(k,v)$ everywhere?

Write $M(d)=d(d+1)/2$. Over an algebraically closed field of characteristic different from two, the codimension is the smaller of

$$
 A=(k-u)[M(b+v)-M(b)-u],\qquad
 B=k[M(b+v)-M(b+u)]-u(v-u).
$$

The first family imposes linear dependence on the outputs modulo pure background terms. The second chooses a common $u$-dimensional linear projection of the differentiated variables. Choosing the projection contributes $u(v-u)$ free parameters. These are the only possible largest components. They coincide at $u=0$. For $u>0$ a tie gives two distinct largest components.

For $n$ homogeneous quadrics on $n$ variables, $n\ge 2$, an identically vanishing Jacobian determinant costs $\binom n2+1$ parameters. For arbitrary polynomials of degree at most two, add a background homogenizing variable and the cost becomes $\binom{n+1}2+1$. The paper also describes all components through rank two.

## A fixed product

Section 6 uses the exceptional-set reduction of [preprint 170](../moving-exceptions/). The number of quadratic observations can be arbitrary. In the example with thirteen separated line factors in distinct clock classes, ten dimensions equal $19/100$ and three equal $4/5$. The maximal affordable cardinalities at budgets 1 through 4 are 5, 10, 11 and 12.

| Four outputs | Output costs | Input costs | Minimum |
|---|---|---|---|
| Degree at most two | 81, 74, 78, 56 | 225, 54, 55, 56 | 54 |
| Homogeneous quadrics | 73, 68, 72, 52 | 205, 50, 51, 52 | 50 |

Both minima occur at budget two and use a common projection. The same costs apply to the volume, slicing and measure exceptions specified in the paper.

[Addendum on mixed generator degrees](README-generators.md) · [Finite checks](../../tools/check_generator_degrees.py)

## Verification

* [Finite block pencils](FinitePencils.md) gives a separate proof of the Schur conditions in Section 3 over any field. A sample of $u+1$ distinct parameters suffices for a pivot of dimension $u$. The cutoff is sharp. The proof works even if some sampled pivots are singular.
* [Incidence](../../formal/QuadraticRank/Incidence.lean) and [Estimate](../../formal/QuadraticRank/Estimate.lean) combine the real dimension inequalities, including the two normalizations, the strict gap for three or more remaining outputs, interpolation and its equality conditions. The dimension estimates from Jordan strata and the extra equation in the equality case are inputs. [Costs](../../formal/QuadraticRank/Costs.lean) verifies the comparison, monotonicity and square specializations.
* [Source](../../formal/QuadraticRank/Source.lean) constructs the budget profile from real weights. [Shortlist](../../formal/QuadraticRank/Shortlist.lean) proves that the full minimum can be taken over the jumping output budgets and just one input budget. The integer implementation doubles all costs to avoid division. [Winner](../../formal/QuadraticRank/Winner.lean) verifies the concrete minima from the thirteen weights, with a strict comparison against every output cost.
* The component geometry, construction of the dimension strata, tangent classification and geometric exceptional-set reduction and attainment remain paper arguments. The independent Python checks exercise exact finite cases, including odd characteristics.

~~~sh
lake build QuadraticRank
lake env lean -t0 -DwarningAsError=true papers/quadratic-rank/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/quadratic-rank/Audit.lean
lake env leanchecker -v QuadraticRank
lake env leanchecker -v --fresh QuadraticRank
python3 tools/check_quadratic_rank.py
~~~
