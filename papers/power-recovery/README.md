<!-- 207 probability -->
# Recovery of symmetric densities from power moments

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/PowerRecovery.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

Consider probability mixtures of the densities proportional to $1-|2x-1|^{2m}$, including their uniform limit. They arise in [Boolean mixing](../boolean-mixing/) and admit a [Legendre moment criterion](../death-kernels/).

The first $N$ even moments determine a reconstruction with optimal worst total variation error of order $N^{-3}$. It can use at most $N+1$ components with freely chosen locations. Restricting these to the first $N+1$ locations gives order $N^{-1}$ even with complete data.

For fixed $1\le p<\infty$, the logarithm of the minimax $L^p$ error for $N$ adaptive power measurements with exponents in $[0,2D]$, $N\le D\le\infty$, is

$$-\min\{\pi\sqrt{N/p},\,\log(N^2D)/p\}+O_p(\log(2N)).$$

The upper designs use predetermined even integer exponents. Below the transition by a fixed margin on the scale $(\log D)/\sqrt N$, the rate is $(N^2D)^{-1/p}$ up to constant factors. In the unrestricted case even arbitrary adaptive linear tests have the same leading exponent. The uniform error with finite linear information is exactly $1/2$.

## Verification

The library proves the explicit total-budget lower bound in Section 3 from the [actual moment integrals](../../formal/PowerRecovery/Moments.lean). The input is a [finite probability mixture](../../formal/PowerRecovery/Inputs.lean) in the uniform coordinate $y=|2x-1|$.

- [Interpolation](../../formal/PowerRecovery/Interpolation.lean) handles repeated and zero queries. The [rounded nodes](../../formal/PowerRecovery/Rounding.lean) obey [simultaneous bounds](../../formal/PowerRecovery/Conditions.lean) for all such queries.
- A [deterministic adaptive protocol](../../formal/PowerRecovery/Protocol.lean) runs first on a fixed input. A [second law](../../formal/PowerRecovery/Pair.lean) has the same transcript and a separated extra moment.
- For every real $p\ge1$, the [error theorem](../../formal/PowerRecovery/Lower.lean) gives an input with $p$th power of the reconstruction error at least $52^{-p}/(1+32768N^2D)$. It assumes finite error integrals on all finite inputs. The total exponent budget is $2ND$, or one may impose the individual limit $2D$.

The extension to strictly positive infinite laws, both upper constructions, the lower exponent for arbitrary linear tests and the uniform endpoint are manuscript proofs.

~~~sh
lake build PowerRecovery
lake env lean -t0 -DwarningAsError=true papers/power-recovery/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/power-recovery/Audit.lean
lake env leanchecker -v PowerRecovery
lake env leanchecker --fresh -v PowerRecovery
~~~
