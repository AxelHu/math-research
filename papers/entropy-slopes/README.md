<!-- 340 geometry -->
# Integer slopes in entropy growth and sharp additive energy bounds

[Paper](paper.pdf) · [Source](paper.tex) · [Lean library](../../formal/EntropySlopes.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

A nonintegral Frostman exponent $0<s<d$ forces finite $s$-energy of the self-convolution. For a probability measure with upper mass constant $C$, put $\Delta=\operatorname{dist}(s,\mathbb Z)$ and let $e_n$ be $2^{sn}$ times the probability that two independent pair sums lie within $2^{-n}$ in the maximum norm. The number of levels with $e_n>Ct$ is $O_d(\Delta^{-1}t^{-1/3})$. This counts the exceptional scales wherever they occur. The paper gives examples showing sharpness and proves Fourier extension estimates for all $q>2$.

The proof first approximates Gaussian entropy slopes by a common integer-valued function. The variation and integrated error are controlled by the growth of the entropy deficit and the dimension. For regular measures with constant $C$ this yields exponential decay in $n$ with a rate of order $\Delta/(1+\log C)$ for fixed $d$. An upper covering count alone gives a different rate, exponential in $\sqrt{\Delta n}$, when combined with the upper mass bound.

## Verification

The library has 34 proof modules and one root. The names below use the namespace `EntropySlopes`.

- `NoiseCurve.drift`, `NoiseCurve.round_mean`, `NoiseCurve.variation_bound` and `NoiseCurve.approximates` use one-eighth-bit time steps and the mean value theorem to construct the integer affine pieces needed on a dyadic grid. `Approximation.visit_sum` and `pack_earlier` count earlier visits to a line whose slope avoids the integers.
- `extract_differences` proves the weighted graph extraction. `energy_mixed`, `root_add`, `energy_remainder` and `energy_pack` prove the removal and disjoint packing bounds. `dyad_carries`, `Carries.cover_transfer`, `labelEntropy_of_differences` and `Piece.earlier` transfer information between levels. `group_count` and `dyadic_weak_third` give the distribution estimate for finite arrays.
- `HasNoiseData.profile` constructs the required profiles on finite sets. `Observation.weak_third` counts finite sets of levels at threshold $p^3$ for a bounded measurable observation with a finite measure and an upper dyadic mass bound. `Observation.endpoint` proves summability and an explicit estimate for the full series of normalized lattice energies. `Observation.near_bound` handles the $5^d$ possible shifts from real pair sums. `Observation.riesz` proves finiteness of the four-sample integral of the inverse $s$-power of the distance between the pair sums, including the infinite value on the diagonal.

### Analytic input

The last results take `HasNoiseData d B` as a hypothesis. For each nonempty finite lattice set and each scale it asks for a differentiable entropy and deficit with the scalar and spectral data of `NoiseCurve`, a bound on the deficit increase by the logarithm of the difference ratio, and comparison with the dyadic label entropies to within $Bd$ bits. The curve data include the two-time trace inequality. The analytic construction by Gaussian smoothing, the continuous common-slope theorem in its full generality, the regular and nonlinear estimates, the Fourier arguments and the sharpness examples are proved in the paper. The library formalizes the deduction from these finite-input curve hypotheses to the Frostman energy endpoint.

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
