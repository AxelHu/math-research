<!-- 342 probability -->
# Entropy increments and fractional powers away from finite subgroups

[Paper](paper.pdf) · [Source](paper.tex) · [Lean library](../../formal/EntropySubgroups.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

For a finite abelian group $G$, let $f_G(u,v)$ be the least entropy of a sum of independent variables with entropies $u,v$ in nats. Requiring the entropies to be at least $u,v$ gives the same minimum. Write $R_G(t)=\min_{V\le G}|t-\log|V||$. For varying groups and admissible thresholds, the gap is strictly positive and satisfies

$$
\tfrac12\log(e^{2u}+e^{2v})-f_G(u,v)\to0
\quad\Longleftrightarrow\quad
|u-v|+R_G(\max(u,v))\to\infty .
$$

On the diagonal in prime order this requires escape from both ends of the entropy interval. The paper gives quantitative bounds in both directions. The question of global separate convexity in the limit along the primes remains open here.

On any discrete abelian group, put $d(Y)=\inf_V\{H(Y\bmod V)+(\log |V|-H(Y))/2\}$ over finite subgroups. For sums $S_n$ of independent copies of a discrete variable of finite entropy, the gain from order $n$ to $n+1$ is at least

$$
\tfrac12\log(1+1/n)\left(1-12\exp\left(7-\frac{d(S_n)}{4e^{12800}}\right)\right).
$$

The constants are large. The point is uniformity in the group and order. Both estimates follow in part from a fractional entropy power inequality whose error is proportional to the excess of the total packing weight over one when that weight exceeds one.

## Verification

The Lean 4.29.0 library has 100 proof modules and one root. It depends on 64 modules from [EntropyIncrements](../entropy-increments/README.md). The audit of the new library covers 1005 declarations, including 866 theorem constants. The namespace is `EntropySubgroups`.

- [Profile/Exact](../../formal/EntropySubgroups/Profile/Exact.lean) proves `Profile.minimum_exact`. [Profile/Bounds](../../formal/EntropySubgroups/Profile/Bounds.lean) proves both estimates and strict positivity. [Profile/Criterion](../../formal/EntropySubgroups/Profile/Criterion.lean) proves the equivalence for a varying family of groups along a filter. The probability vectors allow zero entries.
- [Packing](../../formal/EntropySubgroups/Packing.lean) proves `packing` on countable label spaces with finite label entropies. One can use the actual supports. [Rates](../../formal/EntropySubgroups/Rates.lean) controls its error. [Increments](../../formal/EntropySubgroups/Increments.lean) proves `iid_increment`, `prime_increment` and `subgroup_of_shortfall`. The [mean deletion bound](../../formal/EntropySubgroups/Orders/Mean.lean) allows unequal laws.
- [Model/Character](../../formal/EntropySubgroups/Model/Character.lean) constructs the circle character. [Circle/Windows](../../formal/EntropySubgroups/Circle/Windows.lean) and [Window/Pack](../../formal/EntropySubgroups/Window/Pack.lean) connect the Gaussian observations to the finite packing theorem. [Countable/UniformGap](../../formal/EntropySubgroups/Countable/UniformGap.lean) handles the family of quotient maps simultaneously.
- The converse uses [Theta/Gap](../../formal/EntropySubgroups/Theta/Gap.lean), [Loss/Translate](../../formal/EntropySubgroups/Loss/Translate.lean), [Loss/Balance](../../formal/EntropySubgroups/Loss/Balance.lean) and [Loss/Cyclic](../../formal/EntropySubgroups/Loss/Cyclic.lean). [Section/Step](../../formal/EntropySubgroups/Section/Step.lean) provides a cyclic quotient between consecutive subgroups.

The formal proof uses finite strips and discrete iteration for the interval estimate and finite differences for the theta comparison. The binomial example illustrating sharpness is a paper proof.

## Reproduction

Run the following commands from the repository root.

~~~sh
lake build EntropySubgroups
lake env lean -t0 -DwarningAsError=true papers/entropy-subgroups/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/entropy-subgroups/Audit.lean
lake env leanchecker -v EntropySubgroups
lake env leanchecker -v --fresh EntropySubgroups
~~~

Run pdfLaTeX three times in the paper directory with `SOURCE_DATE_EPOCH=1797903000` and `TZ=UTC` to reproduce the PDF with the same TeX installation.
