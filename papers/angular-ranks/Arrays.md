# From finite arrays to the first-occurrence estimate

The additional formal results are in [TerminalDensity.LocalAdd](../../formal/TerminalDensity/LocalAdd.lean). They connect the samples used in [Preprint 275](../reflected-pins/paper.pdf) to Section 2 of [the paper](paper.pdf). All indices in the library start at zero.

## An estimate on the original samples

At a horizon $N$ write $\alpha_j$ for the incoming information, $R_j$ for the surviving integer rank, $e_j$ for the activity and $Y_j$ for the spatial information **divided by $p$**. A sequence of these data at horizons tending to infinity is called `Samples`. The input has

$$
0\le e_j,Y_j\le1,\qquad pY_j\le\min(\alpha_j,R_j),\qquad \alpha_j\le p,\qquad e_j>0\ \Longrightarrow\ R_j=0.
$$

The arrays are extended to natural indices. Activity vanishes at $j\ge N$. The two smallness hypotheses are

$$
\begin{aligned}
D_N&=\sum_{0\le u<N}e_u\sum_{1\le j<u}(\alpha_j+R_{2u-j}-p)_+=o(N^2),\\
V_N&=\sum_{0\le j<N}|\alpha_{j+1}-\alpha_j|=o(N).
\end{aligned}
$$

The term at $j=N-1$ in the second sum permits an extension by zero. It contributes at most $p$. For $0\le v$, let $C_N(f,v)=N^{-1}\sum_{0\le j<\lfloor Nv\rfloor} f_j$. Write $f^{[N]}(t)=f_{\lfloor Nt\rfloor}$. The hypotheses on the horizon $b>0$ are the following.

- `Samples.Prefix` says that $\liminf C_N(\alpha,v)\ge qv$ for every $v\in[0,b]$.
- `Samples.Visible` says that for every $0\le u<b<v$, the integral of $e^{[N]}$ on $[u,v]$ has positive lower limit. This ensures that $b$ is in the support of every subsequential activity law. For a single limiting law one may instead impose the support condition directly in `Samples.View.first`.

Take $1\le k\le p$, $k-1<q\le k$ and $\gamma=\max(0,p-2q)$. Then `Samples.finite_bound` gives, for each $\epsilon>0$ and all sufficiently late samples,

$$
 (k+\gamma) C_N(e,b)+pC_N(Y,2b)\ \le\ (p+\gamma)b+\epsilon .
$$

This form includes the low angular bound when $2q\le p$. It requires neither a preassigned subsequence nor a common positive lower bound on the nonzero activities.

## How the local rule enters

1. [ArrayBound](../../formal/TerminalDensity/LocalAdd/ArrayBound.lean) sets $A=\mathbf1_{\alpha^{[N]}>i+\rho}$, $B=\mathbf1_{i+R^{[N]}<p}$ and $m=e^{[N]}$. For every $\rho>0$ and $N\ge1$ the genuine triangular integral satisfies
   $$
   \int_0^1\int_0^y A(x)m(y)(1-B(2y-x))\,dx\,dy
   \le \frac4N+\frac1\rho\left(\frac{D_N}{N^2}+\frac{2V_N}N\right).
   $$
   At fixed $y$ the change to $2y-x$ counts each reflected fee at most once. The two neighbouring changes in $\alpha$ account for $2V_N$.
2. [Compact](../../formal/TerminalDensity/LocalAdd/Compact.lean) and [View](../../formal/TerminalDensity/LocalAdd/View.lean) extract one subsequence for all indices, the thresholds $\rho=1/(j+1)$ and the two unthresholded profiles. The limiting primitives are monotone and Lipschitz. Their derivatives give measurable representatives.
3. [Transform](../../formal/TerminalDensity/LocalAdd/Transform.lean), [Weak](../../formal/TerminalDensity/LocalAdd/Weak.lean) and [Certificate](../../formal/TerminalDensity/LocalAdd/Certificate.lean) show that a violation of the addition condition at regular points forces a positive triangular integral. The one-scale estimate used here follows from a translated intersection and union on the real interval. The proof also covers real-valued activities.
4. [Endpoint](../../formal/TerminalDensity/LocalAdd/Endpoint.lean) removes the thresholds, passes the spatial and rank inequalities to the limit, and proves the reflected rule almost everywhere. [Assemble](../../formal/TerminalDensity/LocalAdd/Assemble.lean) constructs `Ranks` and applies `Ranks.first_occurrence` including its coverage, initial-rank and fractional-layer terms. [Readout](../../formal/TerminalDensity/LocalAdd/Readout.lean) gives the stated bound on the original arrays by taking a subsequence of any putative violations.

The finite row estimates, the passage from the geometric and information-theoretic input to the samples, and the later distance-measure argument are independent questions. The formal implication above starts with the two bounds on $D_N,V_N$ and the listed elementary conditions. The analytic construction of those samples and the distance-measure argument remain paper proofs.
