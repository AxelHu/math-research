# From the two projected dimensions to the exceptional-set bound

This note concerns the nonlinear **measure** part of Theorem 1.1.
For $b=k(m-k)$ and $r=q+k$, the original orthogonal projection
argument supplies a countable union of Schubert varieties and a
Borel remainder, both in the operator-norm metric on projectors.
The [new formulation](GrassmannStatement.lean) also bounds the
actual set of projectors where the measure conclusion fails.

## Projection inputs on the original source

Let $\xi$ be the law of the evaluated product Bernoulli address.
For a map into $\mathbb R^k$, and separately for a map into
$\mathbb R^{k+1}$, assume the cited projected log-ball limits
and lower semicontinuity of the two dimension functions on the
whole corresponding spaces of linear maps. Assume positive letter
probabilities. The [projection-input theorem](../../formal/ConditionalPowers/ProjectionInputs.lean)
applies to the same $\xi$ twice, using the index sets
$\mathrm{Fin}(k)$ and $\mathrm{Option}(\mathrm{Fin}(k))$.

Each call gives invariance under the closure of the actual stopping
frames and the uniform lower bound on clipped grid entropy on compact
families above a strict threshold. In particular the clipping size is
chosen after the time scale and before the map. This is also the input
used in the few-history and past-conditioned estimates. The two local
semicontinuity conditions follow by continuous composition, including
the moving extra row indexed by the unit sphere.

[ProjectionLawFromInputs](../../formal/ConditionalPowers/ProjectionLawFromInputs.lean)
inserts all six conclusions into the [orthogonal projection law](../../formal/ConditionalPowers/OriginalGrassmannMeasure.lean).
The rank-plus-cost tests, analytic zero-set nullity, exact dimensions
of the source and image laws, and the chart Frostman principle remain
explicit inputs. The emitted decomposition uses the original cylinder
pieces, mapped to the actual plane.

## One bound for the exceptional set

Test the source inequality at the whole space, whose cost is zero.
At the witness point, the restricted derivative has rank at most the
full derivative rank, hence $t\le r=q+k$. In particular $t>k$ implies
$q\ge1$. The Schubert union has dimension at most
$b-(\lceil t\rceil-k)$ and the Borel remainder has dimension at most
$b-q$. Since $\lceil t\rceil\le q+k$, the latter bound is at most
the former. [ProjectionExceptionalSet](../../formal/ConditionalPowers/ProjectionExceptionalSet.lean)
takes the maximum of these two bounds and uses monotonicity for the
actual failure set.

The [standalone theorem](GrassmannStatement.lean) expands failure as
the negation of the piecewise regular density decomposition together
with both exact conditional dimensions, $t-k$ and $s-k$. It also
gives an ambient Borel cover of the failure set with the same dimension
bound. It makes no measurability assertion for the failure set itself.
The whole-density improvement in the affine case, the set assertion,
and sharpness require further arguments.
