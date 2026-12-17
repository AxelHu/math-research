<!-- 161 geometry -->
# Fourier peaks and the flattening of convolution powers

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/PeakFlat.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

Let $\theta=\limsup_{|\xi|\to\infty}|\widehat\mu(\xi)|$ for a finite-system self-similar probability whose support spans $\mathbb R^d$. For every fixed $0<q<\infty$, the $m$th root of the deficit of either $L^q$ dimension of $\mu^{*m}$ from $d$ tends to **$\theta^2$**. For $q=\infty$ it tends to **$\theta$**, without assuming symmetry. The Hausdorff and packing dimensions of the measure have the finite-order rate.

For the volume of the spectrum in the ball of radius $T$ above threshold $T^{-\delta}$, the upper and lower exponents divided by $\delta\log(1/\delta)$ both tend, as $\delta\downarrow0$, to $1/\log(1/\theta)$ (zero for Rajchman laws). This quantifies the dependence discussed after Theorem 3.10 of [Banaji and Yu](https://arxiv.org/abs/2606.09743).

The upper bounds use a signed approximation with a positive barrier. The lower bounds use a renewal chain and, for nonvanishing peaks, [Rapaport's arithmetic structure](https://arxiv.org/abs/2104.03955). No separation or irreducibility is required.

## Verification

The manuscript contains the proof. Lean checks selected components: the negative-part estimate, pointwise barrier and its iteration for a positive transfer, the complex variance identity and lagged state telescope, stability of a complex cone under successive near rank-one transfers, and the block phase and amplification estimates. This is not an end-to-end formalization of the analytic or arithmetic arguments.

From the repository root:

```sh
lake build PeakFlat
lake env lean -t0 -DwarningAsError=true papers/peak-flat/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/peak-flat/Audit.lean
lake env leanchecker -v PeakFlat
lake env leanchecker --fresh -v PeakFlat
```
