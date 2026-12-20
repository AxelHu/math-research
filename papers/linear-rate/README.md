<!-- 187 probability -->
# Linear rank bounds and exact Boolean rates for iteration by meets and joins

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/LinearRate.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

Given a probability law on a lattice, draw two independent samples and take their meet or join with equal probabilities. This continues [Quantitative uncrossing](../chain-dynamics/). Let $p_n$ be the probability of an incomparable pair after $n$ iterations and $T_n=\sum_{k\ge n}p_k$. For a strictly increasing modular integer rank of span $d$ we obtain
$$
 p_n\le\frac{9d}{2(n+3)^2},\qquad
 T_n\le\frac{9d}{2n+5},\qquad
 T_n\le3\sqrt{2dp_n}-\frac{17}7p_n .
$$
The rank dependence in the bounds for $n^2p_n$, $nT_n$ and $T_n^2/p_n$ is optimal up to absolute factors. The argument uses the expected deficit $V$ of the rank of a meet below the smaller input rank. In the paper the reciprocal step holds at all times with the smaller coefficient $D_*=d-\sum_{i=0}^{d-1}(2i+1)^{-2}$ for $d\ge2$, yielding $T_n^2\le18D_*p_n$. The rank-two case has the sharp estimates $p_{n+1}\le p_n(1-\sqrt{p_n/2})^2$ and $T_n^2\le2p_n$.

For rank two let $b_0=1/2$ and $b_{n+1}=b_n(1-b_n)$. For $n,k\ge1$ the exact envelopes are
$$
 p_n\le 2b_n^2,\qquad T_n\le 2b_n,\qquad
 \operatorname{TV}(\mu_n,\mu_{n+k})\le 2(b_n-b_{n+k}).
$$
The uniform law on any incomparable pair gives equality in all of them, and equality in one identifies such an initial law. Starting at time zero, the crossing and finite-window maxima instead depend on the number of internal points.

On distributive lattices we compute all three asymptotic constants for every orbit. They coincide and add over groups of distinct coordinates with the same marginal. The largest per-rank crossing constant is attained by Boolean blocks of size seven and lies in $(1.945208466,1.945208467)$. A single block of size $k$ gives a crossing constant asymptotic to $36(\log\log k)^4/\pi^4$. The paper gives the next term and an exact variance identity. The potential has a different extremizer.

## Verification

The Lean theorem applies to a lattice with measurable operations, a measurable strictly increasing modular natural-valued rank, a top element of positive rank $d$, and any probability measure. It proves the three displayed bounds above from these hypotheses. For the rank span, start the rank at zero.

- [Intervals](../../formal/LinearRate/Intervals.lean), [midpoint inequalities](../../formal/LinearRate/Midpoints.lean) and [costs](../../formal/LinearRate/Costs.lean) prove the estimates for rank distributions with arbitrary atoms.
- [Flux](../../formal/LinearRate/Flux.lean) and [energy](../../formal/LinearRate/Energy.lean) keep the exact correction for the second replacement.
- [The local inequality](../../formal/LinearRate/Convex.lean) and [the contraction theorem](../../formal/LinearRate/Contraction.lean) prove $V'<V/(1+\sqrt{2V/d}/3)^2$ whenever $V>0$.
- [Iteration](../../formal/LinearRate/Shift.lean), [discrete summation](../../formal/LinearRate/Centered.lean) and [tail bounds](../../formal/LinearRate/Uniform.lean) prove the finite-time estimates, including the correction $17p_n/7$ and $T_n^2\le18dp_n$.
- [Diamonds](../../formal/LinearRate/Strip.lean), [the one-step law](../../formal/LinearRate/StripLaw.lean), [the initial measure](../../formal/LinearRate/StripStart.lean) and [the asymptotic limits](../../formal/LinearRate/StripLimit.lean) give a matching order lower bound for every rank $d\ge2$. They prove $p_n=V_n$, $T_n^2/p_n=2\lfloor d/2\rfloor$ and convergence of both $n^2p_n$ and $nT_n$ to this last quantity.
- The [finite quadrature](../../formal/LinearRate/Quadrature.lean), [effective rank](../../formal/LinearRate/Effective.lean), [contraction](../../formal/LinearRate/Full.lean) and [corrected tail estimates](../../formal/LinearRate/FullTail.lean) establish the $D_*$ improvement at every step, including zero potential and the asymptotic upper bounds.
- The [rank-two density](../../formal/LinearRate/TwoDensity.lean), [one-step contraction](../../formal/LinearRate/TwoBound.lean) and [tail proof](../../formal/LinearRate/TwoTail.lean) give the sharp estimates for all laws. The [equality criteria](../../formal/LinearRate/TwoTime.lean) include the loss of diffuse mass at the first step when the initial law is entirely internal.
- The [finite-time maxima](../../formal/LinearRate/TwoEnvelope.lean) and [finite windows](../../formal/LinearRate/TwoWindow.lean) include simultaneous attainment. The [finite support comparison](../../formal/LinearRate/TwoInitial.lean) and [initial suprema](../../formal/LinearRate/TwoMaxima.lean) cover windows starting at time zero. The library also proves exact total variation [in rank two](../../formal/LinearRate/TwoVariation.lean) and [on the diamonds](../../formal/LinearRate/StripVariation.lean).

The sharpness example for the quadrature factor, the explicit rank-seven construction, the distributive classification and the large-block asymptotics are manuscript arguments. The library imports the existing iteration and monotonicity results in [ChainDynamics.Step](../../formal/ChainDynamics/Step.lean).

~~~sh
lake build LinearRate
lake env lean -t0 -DwarningAsError=true papers/linear-rate/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/linear-rate/Audit.lean
lake env leanchecker -v LinearRate
lake env leanchecker --fresh -v LinearRate
~~~
