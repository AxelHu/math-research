<!-- 292 geometry -->
# Derivatives and Fourier decay for nonlinear conformal systems with overlaps

AxelHu, with Codex · Preprint 292 · [PDF](paper.pdf) · [TeX](paper.tex)

We consider a finite analytic conformal system on a bounded connected open set. The injective branches have derivative norms uniformly below one and the non-singleton compact invariant set lies in the domain. Both orientations are allowed. The symbolic probabilities are strictly positive, normalized and Hölder. There is no separation assumption.

## Results

Suppose there is no single analytic conformal change of coordinate making every branch a similarity. Then for **every real analytic image** of the measure, the following are equivalent.

1. Every affine hyperplane in the target has zero mass.
2. The Fourier transform decays at a polynomial rate.
3. The Fourier transform tends to zero at infinity.

Corollary 1.2 gives affirmative answers to Conjectures 8.1 and 8.2 of [Banaji and Yu, version 2](https://arxiv.org/pdf/2606.09743v2#page=49). For the second conjecture, the case conjugate to similarities uses their Theorem 7.17. The hyperplane condition concerns positive mass on even a single piece. [Examples on disconnected real slices](../two-lines) illustrate the obstruction.

* **Sections 2–5.** Linearize one branch, restrict to the affine span in this coordinate, and consider logarithmic scale together with the full orthogonal part of a derivative. If the angular observation has homogeneous space dimension $h$, the probability of a joint window of radius $r$ is $O(r^{1+h})$ down to $e^{-cm}$ for a word of length $m$, uniformly in any outer composition. Near equality of a quadratic mean controls the lengths and directions of all vectors in a block.
* **Section 6.** Relative slab estimates and small gradients give the analytic result and a finite order version. The Fourier argument groups the stopping words by length without normalizing the mass of a length group.
* **Sections 7–8.** A local limit formula gives an additional factor $m^{-1/2}$, with a determinant constraint when the signs agree. Both joint windows and local limits allow conditioning on every symbol outside the word. A finite Fourier estimate in this setting gives a conditional second moment bound for weighted sums over the multipliers $2^i3^j$.

## Lean coverage

The [library](../../formal/DerivativeDecay.lean) has 30 modules including the root. [Statement.lean](Statement.lean) applies the main formal estimate [Block.high_frequency](../../formal/DerivativeDecay/HighFrequency.lean) to the actual iterated operator. It treats the representation on a real Hilbert space. The initial points for the matrix and the weighting probabilities can differ. The estimate includes the normalizing denominator, the comparison error between the tails, a polynomial loss in the initial tree radius and an exponentially decreasing factor for the number of complete blocks.

| Modules | Scope |
|---|---|
| Mean, Alignment, Block, Regular, Oscillation, Normalization, LocalLoss | Quadratic losses, transport of normalized inputs, comparison with a constant branch and loss somewhere inside each cell. |
| Partition, Damped, Stopping, Transfer | Repeated measurable selections, cone estimates and integrated energy loss on an arbitrary probability space. Damping and Contraction give finite versions. |
| Differential, Frame, Taylor, Casimir, Decay | The conformal tensor identity, reconstruction from gradient and displacement coefficients, energy from a skew sum of squares, Taylor control from two derivatives on segments and a sup norm bound. |
| Words, TwoTails, Density, Constants, Exterior | Word products, stationarity, terminal density, order of parameter choices and comparison after a common prefix. |
| Tree, Cylinders, HighFrequency | A measured tree with variable radii gives a finite partition by first crossings, a lower mass estimate, small children and the combined operator bound. |
| Slabs, GridEnergy, Atoms | Finite escape for Bernoulli weights, the stopped discrete energy inequality and the obstruction from a level set of positive measure. |

The formal proof assumes the geometric and regularity data in the statement, including the charts, change of basis bounds, tree ratios and variations of the fields. It uses a local cone with relative differences. With tree radius $B^\delta$ the Euclidean parameter $u$ and the symbolic stopping radius can be chosen separately. The verification of these hypotheses for the geometric system, reduction to the intrinsic span, spectral decomposition, passage to small balls, Fourier and local limit theorems and orbit application use the paper proofs. The conjectures have no end-to-end Lean proof here.

## Verification

Use the pinned toolchain from the repository root.

```sh
lake build DerivativeDecay
lake env lean -t0 -j1 -DwarningAsError=true papers/derivative-decay/Statement.lean
lake env lean -t0 -j1 -DwarningAsError=true papers/derivative-decay/Audit.lean
lake env leanchecker -v DerivativeDecay
```

The [audit](Audit.lean) checks the transitive axiom dependencies of all 30 library modules. The single compiler recursion helper implements the total definition `Block.words`.
