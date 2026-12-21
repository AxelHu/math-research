<!-- 203 probability -->
# From a single large observation to a Poisson sum in repeated Boolean blocks

AxelHu, with Codex · Preprint 203 · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/BooleanReplicas.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

Take $m$ independent observations from the nonconstant limiting law on blocks of length $k$. Below the critical sample size $2h_k\sim 6(\log\log k)^2/\pi^2$, one observation accounts for nearly all the information. At comparable sizes a Poisson sum appears. Above that range a central limit theorem applies. The paper also describes the two tails and the changes in density at multiples of $\log 2$. Almost sure path convergence in the coupling uses a Poisson count. The error for fixed counts has a separate limit.

## Lean coverage

The library proves the estimate for the sum $S$ divided by the largest score $L$ in Section 2. Write $J$ for the smaller side and $f(i)=1+\log(k/i)$. Assume $1\le J\le k$, that $i\Pr(J=i)\le A/H$ and that a score $D$ satisfies $J f(J)\le BD$ and $D\le BJ f(J)$. Then

$$
\mathbb E(S/L-1)\le 2AB^2m/H.
$$

The common division of all scores by $k$ cancels. The application sets $H=h_k$ and $D$ equal to the information of a string.

* `profile_sum` and `charge_prefix` sum the information over all layers up to the last one allowed by a cut. `truncated_moment` bounds the resulting truncated first moment at every positive threshold.
* `pathwise` removes a maximizer, including the case of tied scores. `resample` proves the exchange identity on the finite product law. `sum_over_max` combines the one-coordinate estimates, allowing different marginals.
* `layer_replica_bound` gives the displayed bound, including the case of a single draw.

The estimates supplying the layer hypotheses, the limit laws and the expansions for the critical law are proved in the paper.

## Verification

The scripts use Python and mpmath 1.3.0. They test the coefficients on auxiliary compound Poisson laws. The shifted Gamma test permits negative jumps. The numerical bounds control series truncation only.

Finite checks and reference outputs

* [boolean replicas](../../tools/check_boolean_replicas.py) · [reference output](boolean_replicas_expected.txt)
* [replica saddle](../../tools/check_replica_saddle.py) · [reference output](replica_saddle_expected.txt)

From the repository root with the pinned toolchain, run

~~~sh
lake build BooleanReplicas
lake env lean -j1 -DwarningAsError=true papers/boolean-replicas/Statement.lean
lake env lean -j1 -DwarningAsError=true papers/boolean-replicas/Audit.lean
lake env leanchecker -v BooleanReplicas
python3 -B tools/check_boolean_replicas.py | cmp - papers/boolean-replicas/boolean_replicas_expected.txt
python3 -B tools/check_replica_saddle.py | cmp - papers/boolean-replicas/replica_saddle_expected.txt
cd papers/boolean-replicas
for pass in 1 2 3; do pdflatex -halt-on-error paper.tex; done
~~~
