<!-- 181 probability -->
# Quantitative uncrossing of probability laws on lattices of finite rank

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/ChainDynamics.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

Draw two independent samples from a probability law on a lattice, then choose their meet or their join with equal probabilities. Iterate on laws. For a bounded strictly increasing integer-valued modular rank of span $d$, with measurable lattice operations and rank, the iterates converge in total variation to a law supported on one finite chain. This limit simultaneously improves all initially integrable submodular objectives. The finite-support version applies to every real submodular objective.

Write $p_n$ for the probability of an incomparable pair, $T_n=\sum_{j\ge n}p_j$, $F=\lfloor d^2/4\rfloor$ and $C=4F^2(d-1)_+$. The tail $T_n$ bounds the distance to the limit and is at most $C/(n+1)$. The step size is at most $p_n\le4C/(n+1)^2$. Both exponents are sharp, even on four points. Also $T_n^2\le C p_n$ gives an error bound at any observed time. Each portion of the path has length at most $F$ times the distance between its endpoints.

The retraction onto chain laws is $d$-Lipschitz in total variation. Its distance from the starting law is at most $1+\lfloor d/2\rfloor$ times the distance to a nearest chain law. Both constants are optimal on Boolean lattices. The paper also sharpens the comparison between squared distance to a nearest chain and incomparable-pair probability and gives lower bounds using concatenated lattices.

## Verification

The library builds on the measurable uncrossing results of [paper 173](../analytic-spectrum/). Its public module is `ChainDynamics` and the declarations retain the namespace `AnalyticSpectrum.Uncross`. The Lean statements take a top element and its rank after normalization. The manuscript derives the normalization from the bounded rank assumption.

- [Quantitative theorem](../../formal/ChainDynamics/Theorem.lean) and [limit construction](../../formal/ChainDynamics/Main.lean) cover the common improving law, expectation bounds, rates and a certificate from the current crossing probability. [Finite support](../../formal/ChainDynamics/Finite.lean) and [objective comparisons](../../formal/ChainDynamics/Strong.lean) specify the two versions of the objective comparison.
- [Nearest chains](../../formal/ChainDynamics/Nearest.lean), [potential](../../formal/ChainDynamics/Potential.lean), [rate](../../formal/ChainDynamics/Rate.lean) and [path length](../../formal/ChainDynamics/Variation.lean) include the nearest-chain identity, residual and stopping bounds, and estimates for each interval of the trajectory.
- [Contraction](../../formal/ChainDynamics/Stability/Contract.lean), [retraction](../../formal/ChainDynamics/Stability/Retract.lean), [comparison](../../formal/ChainDynamics/Stability/Comparison.lean) and [sharp Boolean examples](../../formal/ChainDynamics/Stability/Sharp.lean) prove the two optimal stability factors.
- The [four-point example](../../formal/ChainDynamics/Sharp.lean) proves sharpness of both powers of time for a concrete initial law.

The bound for $m^2$ in Lean uses $(d-1)_+p$, where $m$ denotes the distance to a nearest chain law. The improvement to $(2d-1)p/3$ for $d\ge2$ in Section 8 and the general rank-dependent constructions of Section 9 are manuscript arguments.

~~~sh
lake build ChainDynamics
lake env lean -t0 -DwarningAsError=true papers/chain-dynamics/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/chain-dynamics/Audit.lean
lake env leanchecker -v ChainDynamics
lake env leanchecker --fresh -v ChainDynamics
~~~
