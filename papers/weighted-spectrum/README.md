<!-- 247 geometry -->
# Low-order dimensions, stationary laws and exact overlaps

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/WeightedSpectrum.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

For a finite system of real analytic contractions of an interval, the dimension of order $0<q<1$ is the supremum over ergodic symbol laws of
\[
  \min(1,R/\chi)-\frac{q}{1-q}\frac{J_p}{\chi}.
\]
Here $R$ counts the entropy rate of distinct product maps, $\chi$ is the mean contraction loss and $J_p$ is relative entropy per letter on spellings. The maps have nonvanishing derivatives and no common fixed point. The reference law is positive on every word and satisfies the uniform block approximation in Section 1. Exact relations and arbitrarily close distinct maps are allowed.

Unless the maps become affine in a single analytic coordinate, the maximum over all stationary laws gives the same answer. The stationary optimization also has a pressure formula. For affine systems a strict gap is possible over any prescribed range $0<q\le q_0<1$. Four maps suffice with independent symbols, and two with a stationary finite-order Markov source. For any one fixed system and source, the gap vanishes sufficiently near one.

The paper uses [Exact overlaps for real analytic contractions on the line](../analytic-overlaps/), [Distinct products and the dimension of real analytic attractors](../distinct-pressure/) and [Guarded words and low-order dimensions of self-similar measures](https://github.com/AxelHu/entropy-and-tensors/tree/718c7450b1c71325da75f55ed386fa8d35541c4d/papers/guarded-words/).

## Verification

The general dimension theorems are proved in the paper. The Lean library has four parts and imports no earlier research library.

- [AffineGrid](../../formal/WeightedSpectrum/AffineGrid.lean) gives a complete instance of the strict gap in Section 10. At $q=1/17$, for the 106 rational maps with $(a,b,d)=(49,99,7)$ and high-letter mass $2^{-61}$, `WeightedSpectrum.Affine.Example.grid_strict` compares the limsup on the actual integer floor grids of the coded iid stream with the infimum over every positive product length. The proofs include the probability law, the coding limit, the interval conjugation, the length-two relation, merged masses of product maps, optimization over the finite simplex including zero weights, and the grid estimates. [AffineUnit](../../formal/WeightedSpectrum/AffineUnit.lean) bounds the spatial limsup by $11/16$ and the other side strictly above it. The further strict improvement of the spatial bound below $11/16$ by varying the exponent and the limiting family remain paper arguments.
- [FourGeometry](../../formal/WeightedSpectrum/FourGeometry.lean) proves the four-map instance of Section 11 at $q=1/17$. For the specified four rational branches and dyadic probabilities, `WeightedSpectrum.Four.Example.grid_gap` puts the spatial limsup plus $2^{-24}$ strictly below the infimum over all positive lengths. The estimates include attainment on the product simplex, the true iid stream, the coding map, two branches covering the whole interval and a length-two overlap. [FourGap](../../formal/WeightedSpectrum/FourGap.lean) also gives the bound for every probability measure on the interval satisfying the specified stationarity equation. The proof uses direct prefix exclusions and rational weights.
- [FourNoFinite](../../formal/WeightedSpectrum/FourNoFinite.lean) proves both true limits and strict nonattainment in this four-map instance. At $q=1/17$, `WeightedSpectrum.Four.Example.two_limits_strict` gives
  $D\le 7/8$, $7/8+2^{-24}< B=\lim_n B_n=\inf_{n\ge1} B_n$, and $B<B_{kn}<B_n<1$ for all $n\ge1$ and $k\ge2$. Here $D$ is the limit of the grid entropy per level on the actual infinite Bernoulli stream, with integer dyadic levels. [FourConvergence](../../formal/WeightedSpectrum/FourConvergence.lean) treats convergence under stationarity, and [FourMultiples](../../formal/WeightedSpectrum/FourMultiples.lean) proves strict decrease along proper multiples through an equality tilt and the collision of two factorizations. The results do not assert monotonicity along consecutive lengths. Real-valued grid parameters, the uniform family over arbitrary initial intervals of orders and the binary Markov example remain paper arguments.
- [Angle](../../formal/WeightedSpectrum/Angle.lean) moves a strict gap to an unsaturated maximizer of the compact envelope while preserving at least half the gap. [Ledger](../../formal/WeightedSpectrum/Ledger.lean) combines the three observations and bounds the change in deficit per retained slot. [Resolution](../../formal/WeightedSpectrum/Resolution.lean) takes the infimum over packets and proves the conditional identification. Its `HasTransfer` input includes existence of the packet construction with the displayed information, duration and cost bounds. The geometric and probabilistic construction and the verification of those inputs are in the paper.
- [Faces](../../formal/WeightedSpectrum/Faces.lean), [Endpoint](../../formal/WeightedSpectrum/Endpoint.lean) and [LowOrders](../../formal/WeightedSpectrum/LowOrders.lean) prove the optimization in the corollary of Section 9. For semicontinuous rates on a compact set with the stated mixture property, the zero-cost maximum and each uncapped maximum have extreme representatives. The two capped suprema agree near order one and the left limit is the capped zero-cost maximum. The library proves how common positive durations change the mixture weights. The identification of the abstract set with stationary laws, its extreme points with ergodic laws, and the rate hypotheses for the dynamical system are manuscript steps.

Use Lean 4.29.0 with the repository's Mathlib dependency. From the repository root, after registering the library, run

```sh
lake build WeightedSpectrum
lake env lean -t0 -DwarningAsError=true papers/weighted-spectrum/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/weighted-spectrum/Audit.lean
lake env leanchecker --fresh WeightedSpectrum
```

The audit traverses every local declaration and its dependencies, checks the module count, rejects unsafe declarations and local axioms, and allows only `propext`, `Classical.choice` and `Quot.sound` in the proof dependencies.
