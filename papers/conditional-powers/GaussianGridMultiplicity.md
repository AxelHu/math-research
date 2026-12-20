# Cylinder counts on rotating planar slices

This note continues [the local slice theorem](GaussianGridLocalSlices.md)
and records the [independent Lean statement](GPBranchCountStatement.lean).
The new ingredients are a tail-length identity, a sharp critical cover
and a local lower bound for the oscillation.

## Results

Take the uniform law $\mu$ on the attractor $K$ of the maps
$z\mapsto a+z/b$, with $a$ in the $13$ by $13$ grid of Gaussian
integers centred at zero and $b=-117+44i$. Put
$$
u=b/125,\quad d=\frac{\log169}{\log125},\quad
s=d-1>0,\quad \rho=125^s=\frac{169}{125}.
$$
For $|v|=1$ write $\pi_v z=\operatorname{Re}(vz)$,
$N_v=\pi_v K$, $\sigma_v=(\pi_v)_*\mu$, and
$K_{v,y}=K\cap\pi_v^{-1}\{y\}$. Denote the Lebesgue density of the
absolutely continuous part of $\sigma_v$ by $f_v$ and the conditional
law of $\mu$ by $\kappa_{v,y}$. For level $n$ let
$$
A_n(v,y,U)=\#\{w: |w|=n,\ S_w K\cap K_{v,y}\cap U\ne\varnothing\},
\qquad B_n(v,y,U)=\rho^{-n}A_n(v,y,U).
$$
Here $S_w$ is the similarity of the word $w$. Omit $U$ for the whole
plane. Each address word counts once, including at overlaps of the
projections. Define $v_n=vu^{-n}$, $\ell_n=|N_{v_n}|$ and
$L_v=\limsup_n\ell_n$.

* **Every fixed direction.** For Lebesgue-almost every real $y$,
  $\mathcal H^s(K_{v,y})=0$, and simultaneously for every $U\subseteq
  \mathbb C$,
  $$
  \liminf_n B_n(v,y,U)=0,\qquad
  \limsup_n B_n(v,y,U)\le50 f_v(y)<\infty.
  $$
  If the projected law is singular the normalized counts tend to zero
  for Lebesgue-almost every $y$. This gives no assertion at a typical
  value sampled from that singular law.
* **A fixed absolutely continuous direction.** If $\ell_{n_j}\to L$
  and $n_j\to\infty$, then for every Borel set $A$,
  $$
  \int_A B_{n_j}(v,y)\,dy\ \longrightarrow\ L\,\sigma_v(A).
  $$
  Equivalently $B_{n_j}$ tends weakly in $L^1$ to $L f_v$. Indeed the
  integrals against bounded simple functions converge by linearity,
  and the total masses are at most $25$. The setwise assertion is the
  one checked in Lean.
* **Typical directions.** For Lebesgue-almost every real $\theta$, put
  $v=e^{i\theta}$. Then $0<|N_v|\le L_v\le25$. For Lebesgue-almost
  every $y$ in the entire $N_v$, every open $U$ meeting $K_{v,y}$
  satisfies
  $$
  \dim_H(K_{v,y}\cap U)=s,\qquad
  \lim_n\frac{\log A_n(v,y,U)}n=\log\rho,
  $$
  $$
  0<L_v f_v(y)\kappa_{v,y}(U)
    \le\limsup_n B_n(v,y,U)\le50 f_v(y)<\infty.
  $$
  The zero lower limit and critical Hausdorff nullity still hold.
  The same conclusions hold at $\sigma_v$-almost every value by
  equivalence of the two measures on $N_v$. No exceptional angular
  dimension estimate is asserted for this last result.

## Proof

**The first moment and the small subsequences.** For $r_n=125^{-n}$
the projected word set
$Y_w=\pi_v(S_w K)=\pi_v(S_w0)+r_n N_{v_n}$
has length $r_n\ell_n$. Consequently
$$
B_n(v,y)=\rho^{-n}\sum_{|w|=n}\mathbf1_{Y_w}(y),
\qquad \int B_n(v,y)\,dy=\rho^{-n}169^nr_n\ell_n=\ell_n.
$$
The grid lies in the disk of radius $12/(1-1/125)<25/2$, so
$\ell_n\le25$. Every tail of $(v_n)$ is dense. Projection length is
upper semicontinuous by compactness and outer regularity, and some
direction has length zero by [the null projection construction](../gaussian-pins/).
Thus $\liminf_n\ell_n=0$ for every $v$. Fatou gives
$\int\liminf_n B_n(v,y)\,dy=0$. Monotonicity gives the same zero
lower limit for all local counts simultaneously.

**Critical covers.** Each word set has diameter at most $25r_n$.
The hit words cover $K_{v,y}\cap U$, hence for each $a>0$,
$$
\mathcal H^a(K_{v,y}\cap U)
 \le 25^a\liminf_n A_n(v,y,U)125^{-na}.
$$
At $a=s$ this proves the asserted zero measure. Conversely, when the
local dimension is $s$, any $0<a<s$ gives
$A_n(v,y,U)>125^{na}$ eventually. Otherwise a subsequence would give
finite $\mathcal H^a$ measure.

**Upper density.** If $Y_w$ contains $y$, it is contained in
$I_n(y)=\overline B(y,25r_n)$. The symbolic cylinders are disjoint
and each has probability $169^{-n}$. Therefore
$$
B_n(v,y,U)\le B_n(v,y)
 \le125^n\sigma_v(I_n(y))
 =50\frac{\sigma_v(I_n(y))}{|I_n(y)|}.
$$
Differentiation of measures proves the upper bound, even when
$\sigma_v$ is singular. Together with the subcritical lower bounds this
proves the log rate for all the open pieces given by the local slice theorem.

**Return from small values.** Assume $\sigma_v\ll dy$. For an open
$U$ let $P_n(v,y,U)$ be the normalized count restricted to words with
$S_w K\subseteq U$. For a Borel set $A$ and a random address $x$, put
$$
D_n(x)=125^n|Y_{x|n}\cap A|\,
       \mathbf1_{\{S_{x|n}K\subseteq U\}}.
$$
Uniform prefix probabilities give
$\mathbb E D_n=\int_A P_n(v,y,U)\,dy$ exactly. If the coded point
belongs to $U$ and its observation $y$ lies in $A$, the word set
eventually lies in $U$. Almost surely $y$ is then a density point of
$A$, by absolute continuity. For those addresses,
$$
\ell_n-D_n(x)\le50\frac{|I_n(y)\setminus A|}{|I_n(y)|}\to0 .
$$
Take $n_j\to\infty$ with $\ell_{n_j}\to L$. Fatou yields
$$
L\mu(U\cap\pi_v^{-1}A)
 \le\liminf_j\int_A P_{n_j}(v,y,U)\,dy.
$$
For $U=\mathbb C$ apply this also to $A^c$. The exact first moment
forces convergence on $A$ without any boundary condition.

For the local estimate take $L=L_v$ and bound the last integral from
above by the integral of $\sup_{n\ge k} B_n(v,y,U)$ for each fixed
$k$ and all sufficiently large $j$. Disintegration gives
$\mu(U\cap\pi_v^{-1}A)=\int_A f_v(y)\kappa_{v,y}(U)\,dy$.
Comparison on all Borel $A$ gives the pointwise inequality almost
everywhere. Take the countable intersection over $k$ and finite
unions from a countable basis. Every compact subset of an open $U$
lies in such a finite union contained in $U$. Inner regularity of the
conditional law now gives the lower bound for all open $U$ at once.

Finally, apply Poincaré recurrence to the closed superlevel sets of
projection length at rational thresholds. This gives $L_v\ge|N_v|$
at almost every angle. The local slice theorem gives mutual absolute
continuity on the whole image and full conditional support. Hence
$f_v(y)>0$ and every open piece meeting the fibre has positive
conditional probability at the same typical value. This proves the
strict positivity of the upper limit.

## Lean entry points

* [Exact first moment](../../formal/ConditionalPowers/GPCountBudget.lean)
  and [collapse](../../formal/ConditionalPowers/GPCountCollapse.lean).
* [Critical covers](../../formal/ConditionalPowers/GPCountHausdorff.lean)
  and [growth rate](../../formal/ConditionalPowers/GPCountRate.lean).
* [Address transport](../../formal/ConditionalPowers/GPCountTransport.lean),
  [density points](../../formal/ConditionalPowers/GPCountRecovery.lean)
  and [setwise convergence](../../formal/ConditionalPowers/GPCountWeak.lean).
* [All open pieces](../../formal/ConditionalPowers/GPCountBasis.lean)
  and [combined result](../../formal/ConditionalPowers/GPMultiplicity.lean).
