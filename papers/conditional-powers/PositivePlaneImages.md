# Positive projected volume with a common exceptional set

In the [orthogonal measure theorem](GrassmannStatement.lean), write
$\xi$ for the evaluated product law, $\rho=G_*(\xi|_U)$ for its image,
$t>k$ for the exact dimension of $\rho$, and $b=k(m-k)$. Identify a
$k$-plane $K$ with its orthogonal projector in the operator-norm
metric. Write $P_K$ for orthogonal projection **into** $K$ and
$\operatorname{vol}_K$ for its intrinsic Euclidean volume.

The [positive projection theorem](PositiveProjectionStatement.lean)
retains the measure theorem's assumptions, including the projected
and joint local dimension and semicontinuity inputs, the rank and
cost tests, analytic zero-set nullity, and the chart Frostman principle.
There is a Borel exceptional set of dimension at most
$b+k-\lceil t\rceil$. Outside it,

* $(P_K)_*\rho\ll \operatorname{vol}_K$,
* $\operatorname{vol}_K(P_K S)>0$ for every $S$ with $\rho(S)>0$,
* $\operatorname{vol}_K(P_K G(A))>0$ for every $A$ with
  $(\xi|_U)(A)>0$.

One cover works simultaneously for all these sets. The assertions use
outer mass and outer volume, so neither the sets nor their images have
to be measurable.

## Proof

The [plane law](../../formal/ConditionalPowers/PositivePlaneImages.lean)
writes $(P_K)_*\rho$ as a countable sum of regular measures with
densities relative to $\operatorname{vol}_K$. Absolute continuity
passes to the sum. For any set $S$,

$$
\rho(S)\le (P_K)_*\rho(P_K S).
$$

The right side vanishes when $P_K S$ has zero outer volume. Applying
the same image inequality to $G$ gives the source assertion. Hence the
failure set of the simultaneous conclusions is contained in that of
the orthogonal measure theorem. A Borel hull preserves its dimension
bound.

## A single witness for the rounded bound

For a set $S$ of dimension $a>k$, suppose one such image law satisfies
$\rho(S)>0$ and $t>\lceil a\rceil-1$. Then
$\lceil t\rceil\ge\lceil a\rceil$, so the set of planes with
$\operatorname{vol}_K(P_K S)=0$ has dimension at most
$b+k-\lceil a\rceil$. This includes integral $a$, where a witness
with $a-1<t<a$ suffices. Existence of a suitable witness for any
particular set is an additional step. The argument uses no claim that
the sum of the densities retains the regularity of its pieces.
