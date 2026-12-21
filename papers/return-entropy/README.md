<!-- 224 probability -->
# Fast returns force rational atoms for circle multipliers

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/ReturnEntropy.lean) · [Statements](Statement.lean) · [Audit](Audit.lean) · [Finite checks](../../tools/check_return_entropy.py)

Preprint 224, AxelHu with Codex. Take two multiplicatively independent integers $p,q\ge 2$. They can have common prime divisors. Suppose a probability measure on the circle is invariant under both multipliers.

If for some $a>0$ and every sufficiently large integer $d$ one can find $1\le k\le e^d$ such that $1-|\widehat\mu(k)|=O(d^{-a})$, the measure gives full mass to rational points. The mass with reduced denominator exceeding $e^d$ is $O_\varepsilon(d^{-a+\varepsilon})$ for every $\varepsilon>0$. The same conclusion holds if the image under multiplication by $k$ gives mass $O(d^{-a})$ to an open arc of length bounded below. The frequency and the arc may depend on $d$. We do not establish the existence of such frequencies for a general zero-entropy law.

## A finite orbit estimate

For any point $x$ let $D_N$ be the mean of $\|p^i q^j x\|^2$ over $0\le i,j<N$, where the norm is distance to zero on the circle. For every $0<\sigma\le\gamma<1$ and $n\ge1$ the proportion of visits at distance at least $e^{-n}$ is at most

$$
 C_{p,q,\sigma,\gamma}\left(n^\sigma D_N+(n/N)^\gamma\right).
$$

Integrating this bound and letting $N$ grow yields the concentration estimate used for consecutive rational grids. The paper adapts the valuation polygons and fixed-line argument of [OpenAI Codex and Cinna Davis](https://itsdavis.com/solved-conjectures/results/erdos-1146-expansion/bases/). The constants need not be effective.

## Entropy and spectral approximation

For the Shannon entropy of the equal half-open grid of size $r$, we prove

$$
 H_r(\mu)\le\log k+(1+\gamma)(1-|\widehat\mu(k)|)\log r+C_{p,q,\gamma}
$$

for every $\gamma>0$. There is also a bound for compact families of lower semicontinuous nonnegative costs normalized under Haar measure. For a single multiplier, polynomial approximation of the coordinate in $L^2$ by sums of $m$ eigenfunctions at rate $O(m^{-a})$ implies atomicity for $a>1/2$. A rotation example attains $a=1/2$ without atoms. See the paper for hypotheses, sharpness and the distinction between a near return and approximation in arbitrary eigenspaces.

[Addendum on inverse-fiber entropy on the punctured circle](README-punctured-circle.md) · [Finite checks](../../tools/check_punctured_circle.py)

## Verification in Lean

The library gives an explicit reduction to estimates on horizontal sections. Its statements separate the following steps.

* `Line` charges medium intervals to gaps once the arithmetic inequality on one line is given. Several primes can choose the same interval.
* `Profile`, `Bands` and `Certificate` sum the long-section contribution and absorb the recurrence uniformly over the finite square. The parameter record contains the numerical contraction condition. `Orbit` proves the passage to invariant measures by integration.
* The Fourier and grid modules prove the chord, variance, image-law, spacing and summability steps, including a bound for a specific grid at every large height. The last reader statement derives both rational support and an explicit denominator-tail estimate from `Parameters.polygonEstimates`.

The construction of the polygons, the application of the $S$-adic Subspace Theorem and the proof that the section distributions satisfy those input estimates are on paper. The general-cost, entropy and spectral arguments are also on paper. The axiom audit covers all fifteen modules. It permits propositional extensionality, classical choice and quotient soundness.

Run in the pinned repository environment.

```sh
lake build ReturnEntropy
lake env lean -j1 -t0 -DwarningAsError=true papers/return-entropy/Statement.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/return-entropy/Audit.lean
set -- ReturnEntropy
for file in formal/ReturnEntropy/*.lean
do
  set -- "$@" "ReturnEntropy.$(basename "$file" .lean)"
done
lake env leanchecker -v "$@"
python3 -B tools/check_return_entropy.py
```

The Python checks use exact integer decisions for both roundings, including non-coprime bases and unbounded sections. They also exercise every jump of sample square tails, ties among maximizing intervals, carries in signed digits, and the finite-grid example with an exact return.
