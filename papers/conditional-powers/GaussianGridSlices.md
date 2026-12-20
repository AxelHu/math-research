# Slicing the rotating Gaussian grid

Let $b=-117+44i$, $|b|=125$ and
$A=\{j+ik:-6\le j,k\le6,\ j,k\in\mathbb Z\}$.
Let $\mu$ be the distribution of $\sum_{n\ge0} b^{-n}X_n$ for independent
uniform $X_n$ in $A$, and let $K$ be the compact set of all these sums.
Put
$$
 d=\frac{\log169}{\log125},\qquad
 \pi_v(z)=\operatorname{Re}(vz),\qquad
 \sigma_v=(\pi_v)_*\mu,\qquad N_v=\pi_v K
 \quad (|v|=1).
$$
The [all-directions argument](GaussianGridProjections.md) proves
$\dim_H N_v=1$ and exact dimensionality of $\sigma_v$ with dimension
one for every $v$. Here we study the failure of absolute continuity
and the size of the geometric slices $K_{v,y}=K\cap\pi_v^{-1}\{y\}$.

## Conclusions

The two sets
$$
 T=\{v:\mathcal L^1(N_v)=0\},\qquad
 S=\{v:\sigma_v\perp\mathcal L^1\}
$$
are each **dense $G_\delta$ sets of Hausdorff dimension zero** on the
direction circle. The explicit recurrent set $D$ of the earlier argument
satisfies $D\subseteq T\subseteq S$. The lattice pure-type theorem gives
$S=\{v:\sigma_v\not\ll\mathcal L^1\}$. The inclusions do not assert
$T=S$ or $D=T$.

For every direction $v$, Lebesgue-almost every $y$ satisfies
$\dim_H K_{v,y}\le d-1$. For $v\in T$, almost every such slice is empty
and the Lebesgue essential supremum of the slice dimensions is zero.

There is a single set $E\supseteq S$ of Hausdorff dimension zero such
that for all $v\notin E$ the following hold.

* $\sigma_v\ll\mathcal L^1$ and $\mathcal L^1(N_v)>0$.
* For $\sigma_v$-almost every $y$ the conditional source law given
  $\pi_v=y$ is exact dimensional with dimension $d-1$, and
  $\dim_H K_{v,y}=d-1$ at the same $y$.
* This joint conclusion holds on a set of positive Lebesgue measure.
  The Lebesgue essential supremum of $\dim_H K_{v,y}$ is $d-1$.

In particular these conclusions hold for Lebesgue-almost every angle
$\theta\in\mathbb R$ with $v=e^{i\theta}$. The preimage of $E$ under
the real angle map also has Hausdorff dimension zero.
The [Lean statement](GPExceptionalDirectionsStatement.lean) specifies
the measures at each quantifier.

## 1. Exact dimensions for the product theorem

For every real linear map $M$ from $\mathbb C$ to a finite-dimensional
real normed space the law $M_*\mu$ is exact dimensional with dimension
$$
 \lambda(M)=\min\{\operatorname{rank}_{\mathbb R} M,d\}.
$$
Indeed a map of rank zero gives a point mass, and a map of rank two is
bi-Lipschitz onto its range. At rank one choose a nonzero vector $u$ in
the kernel and let $w=-iu/|u|$. Then
$M(z)=\pi_{\bar w}(z) M(w)$, where $M(w)\ne0$. Apply the earlier
one-dimensional result and the bi-Lipschitz invariance of exact
dimensionality. The rank is lower semicontinuous, as is $\lambda$.
This [calculation](../../formal/ConditionalPowers/GPLinearObservation.lean)
works for both the line coordinates and the extra coordinate used to
test conditional dimensions.

Use the [one-factor presentation](../../formal/ConditionalPowers/GPProductModel.lean)
of the product coding with the same 169 positive weights. Its address
measure maps to $\mu$ after evaluation at the unique factor. All steps
contract by $125^{-1}$ and have elapsed time $\log125$. Two addresses
with the same tail differ by the first digit difference. These
differences include both $1$ and $i$, giving full real affine span.
The zero space of cost $d$ and the whole space of cost zero realize
the displayed minimum, because the restricted ranks are zero and
$\operatorname{rank} M$. The analytic output is the evaluation
isomorphism of rank two on the whole space.

Thus the [product theorem](../../formal/ConditionalPowers/ProductProjection.lean)
applies to this very law. In its notation $k=q=1$, $m=2$ and $t=s=d$
with $\lceil d\rceil=2$. The incidence and remainder dimensions are
bounded by $1+1-2=0$ and $1-1=0$ respectively. Their union is a
[zero-dimensional operator set](../../formal/ConditionalPowers/GPProductPlanes.lean).
Both the ordinary and augmented labels have been proved above. The
product theorem supplies the required Frostman step internally.

## 2. Returning to scalar coordinates

Write $\Pi_v$ for the orthogonal projection onto
$(\ker\pi_v)^\perp=\mathbb R\bar v$. Then
$2\Pi_v(1)=1+\bar v^2$. Subtract at $v,w$ to obtain
$$
 |v-w|\,|v+w|\le 2\|\Pi_v-\Pi_w\|.
$$
If $|v-w|\le1$, then $|v+w|\ge1$. The inverse on each circle ball of
radius $1/2$ therefore has Lipschitz constant at most two. A countable
cover gives the [dimension bound for the preimage](../../formal/ConditionalPowers/GPDirectionOperator.lean)
without identifying antipodal points. The same argument works for the
[real angle map](../../formal/ConditionalPowers/GPAngleBound.lean),
using $|x-y|/2\le|\sin(x-y)|\le|e^{ix}-e^{iy}|$ for $|x-y|\le1$.

The scalar coordinate $\pi_v$ is an invertible real linear relabeling
of the orthogonal observation. Absolute continuity transfers under this
relabeling, and the same conditional source law is obtained almost
everywhere. That conditional law is carried by $K_{v,y}$. Its exact
dimension gives the lower bound for the geometric slice. Coarea gives
the upper bound for Lebesgue-almost every $y$, hence also
$\sigma_v$-almost everywhere by absolute continuity. The resulting
[simultaneous equality](../../formal/ConditionalPowers/GPScalarSlices.lean)
holds on a set of full $\sigma_v$ measure, which must have positive
Lebesgue measure. This also gives the claimed essential supremum.

## 3. The actual exceptional loci

For $\delta>0$, the condition $\mathcal L^1(N_v)<\delta$ is open.
Enclose the compact image in an open set of length below $\delta$.
Nearby directions still take $K$ into that set by joint continuity
and compactness. Intersection over a sequence $\delta\downarrow0$
gives $T$.

For $S$ use the open condition that some compact $C\subseteq\mathbb C$
and open $U\subseteq\mathbb R$ satisfy
$$
 \pi_v C\subseteq U,\qquad \mu(C^c)<\delta,\qquad
 \mathcal L^1(U)<\delta .
$$
A singular law satisfies this condition for every $\delta$ by regularity.
Conversely if it holds along $\delta\downarrow0$, any measure dominated
by both $\sigma_v$ and length has total mass at most $2\delta$ by
splitting over $U$ and its complement. Thus the measures are mutually
singular. This proves the [two $G_\delta$ claims](../../formal/ConditionalPowers/GPExceptionalTopology.lean).
Density follows from $D\subseteq T$. The dimension bounds follow from
$T\subseteq S\subseteq E$ in the [combined theorem](../../formal/ConditionalPowers/GPExceptionalDirections.lean).
