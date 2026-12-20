<!-- 190 analysis -->
# Entropy and the cost of mixing tests

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/MixtureCosts.lean) · [Statements](Statement.lean) · [Audit](Audit.lean) · [Exact checks](../../tools/check_mixture_costs.py)

For nonnegative tests on a probability space, compare the integral of a mixture with the best assignment of disjoint parts of the space. The weights can be finite or countable. Put $u=1/q$, $p=1/(1-u)$ and let $H$ be the Shannon entropy in nats. For indicators with positive costs the optimal penalty in the power scale of the paper satisfies
$$
\Gamma(u)^p K_{\rm ind}=H+O_q(1).
$$
For general nonnegative tests the exact optimizer comes from independent standard Fréchet variables. The expansion at large entropy has an additional $\log H$ term. At a fixed positive mixture of finite entropy the paper characterizes all maximizing sequences by the joint laws of the ratios of the tests. A uniform finite bound on the number of positive ratios of even one pair forces a strict loss.

## Verification

The files [Compensation](../../formal/MixtureCosts/Compensation.lean), [Profile](../../formal/MixtureCosts/Profile.lean) and [Averaged](../../formal/MixtureCosts/Averaged.lean) prove the correction at the logarithmic cutoff and its average. The latter assumes a probability law with the displayed tail and moment inequalities. [ThreeDirections](../../formal/MixtureCosts/ThreeDirections.lean) proves that for two vectors in the Euclidean unit disk, any assignment of the three specified directions to the two vectors produces a normalized inner product at most $119/120$ in at least one direction. This proves the deterministic deficit used at order two.

The exponential race and the derivation of its distribution, the lower constructions, the asymptotic expansion, and the measure-theoretic stability statement are proved in the paper. The formal files do not assert those results as axioms.

Run these commands from the repository root with the locked Lean and mathlib versions. The last check uses only the Python standard library.

~~~sh
lake build MixtureCosts
lake env lean -j1 -t0 -DwarningAsError=true papers/mixture-costs/Statement.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/mixture-costs/Audit.lean
lake env leanchecker --fresh MixtureCosts
python3 -B tools/check_mixture_costs.py
~~~

The script enumerates assignments on three finite models and tests their dual descriptions. It also certifies the numerical deficit with rational square-root enclosures and checks 768 two-label indicator models.

To build the article, change to this directory and run three passes.

~~~sh
for i in 1 2 3; do pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode paper.tex; done
~~~
