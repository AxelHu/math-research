<!-- 340 geometry -->
# Integer slopes in entropy growth and sharp additive energy bounds

[Paper](paper.pdf) · [Source](paper.tex) · [Lean library](../../formal/EntropySlopes.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

A nonintegral Frostman exponent $0<s<d$ forces finite $s$-energy of the self-convolution. For a probability measure with upper mass constant $C$, put $\Delta=\operatorname{dist}(s,\mathbb Z)$ and let $e_n$ be $2^{sn}$ times the probability that two independent pair sums lie within $2^{-n}$ in the maximum norm. The number of levels with $e_n>Ct$ is $O_d(\Delta^{-1}t^{-1/3})$. This counts the exceptional scales wherever they occur. The paper gives examples showing sharpness and proves Fourier extension estimates for all $q>2$.

The proof first approximates Gaussian entropy slopes by a common integer-valued function. The variation and integrated error are controlled by the growth of the entropy deficit and the dimension. For regular measures with constant $C$ this yields exponential decay in $n$ with a rate of order $\Delta/(1+\log C)$ for fixed $d$. An upper covering count alone gives a different rate, exponential in $\sqrt{\Delta n}$, when combined with the upper mass bound.

## Verification

The library has 52 proof modules and one root. The names below use the namespace `EntropySlopes`.

- `NoiseCurve.drift`, `NoiseCurve.round_mean`, `NoiseCurve.variation_bound` and `NoiseCurve.approximates` use one-eighth-bit time steps and the mean value theorem to construct the integer affine pieces needed on a dyadic grid. `Approximation.visit_sum` and `pack_earlier` count earlier visits to a line whose slope avoids the integers.
- `extract_differences` proves the weighted graph extraction. `energy_mixed`, `root_add`, `energy_remainder` and `energy_pack` prove the removal and disjoint packing bounds. `dyad_carries`, `Carries.cover_transfer`, `labelEntropy_of_differences` and `Piece.earlier` transfer information between levels. `group_count` and `dyadic_weak_third` give the distribution estimate for finite arrays.
- `HasNoiseData.profile` constructs the required profiles on finite sets. `Observation.weak_third` counts finite sets of levels at threshold $p^3$ for a bounded measurable observation with a finite measure and an upper dyadic mass bound. `Observation.endpoint` proves summability and an explicit estimate for the full series of normalized lattice energies. `Observation.near_bound` handles the $5^d$ possible shifts from real pair sums. `Observation.riesz` proves finiteness of the four-sample integral of the inverse $s$-power of the distance between the pair sums, including the infinite value on the diagonal.

### The real line

The [Gaussian modules](../../formal/EntropySlopes/Gaussian/) use the finite Gaussian channels of [paper 341](../entropy-increments/) with two singleton blocks. The full signal is the difference of two independent draws. Its time is shifted by half a bit. The two one-point curves are averaged, so the argument does not need a separate reflection identity.

- `Gaussian.Pair.compare` gives a two-time comparison with coefficient 6 for the average of the two scalar Fisher quantities. `Gaussian.Lattice.curve_close` bounds the error in nats between the Gaussian information and the entropy of a cell label. `Gaussian.line_data` constructs `HasNoiseData 1 12` for every required finite set. `Observation.line_endpoint` and `Observation.line_riesz` use it directly.
- `Gaussian.real_self_convolution` starts from a finite Borel measure on the real line, $0<s<1$ and $\mu(B(x,r))\le Cr^s$ for $0<r\le1$. The conclusion is finiteness of the integral of $|u-v|^{-s}$ against two copies of the actual convolution $\mu*\mu$. Its value on the diagonal is $+\infty$. The support may be unbounded.
- `Gaussian.real_weak_third` counts all levels where $e_n\ge 5Cp^3$ for any $p>0$. For a finite measure the definition of $e_n$ uses the mass of the near-collision event under $\mu^{\otimes 4}$, without dividing by the total mass. For a probability measure, take $p=(t/5)^{1/3}$ to obtain the count in the introduction. The number of such levels times $p\min(s,1-s)$ is at most a fixed numerical constant times the mass of the measure. Passing through restrictions to bounded sets retains the non-strict threshold.

### Remaining analytic input

The real-line endpoint above concerns self-convolution. The reflected convolution is treated in the paper. In higher dimension, the endpoint deductions still take `HasNoiseData d B` as input. For each nonempty finite lattice set they require a differentiable entropy and deficit with the scalar and spectral data of `NoiseCurve`, including the two-time trace inequality, a deficit budget and the comparison to dyadic entropies. The library does not yet supply those higher-dimensional curves. The continuous common-slope theorem in its full generality, the regular and nonlinear estimates, the Fourier arguments and sharpness examples are proved in the paper.

### Reproduction

Use the repository toolchain (Lean 4.29.0) and run the following commands from the repository root.

```sh
lake build EntropySlopes
lake env lean -t0 -DwarningAsError=true papers/entropy-slopes/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/entropy-slopes/Audit.lean
lake env leanchecker -v EntropySlopes
lake env leanchecker -v --fresh EntropySlopes
```

The statement reader prints the hypotheses and selected types. The audit checks the declarations in the entire library and allows only `propext`, `Classical.choice` and `Quot.sound`.
