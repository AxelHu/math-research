<!-- 323 additive -->
# A local Pollard inequality with a sharp mesh error

[Paper](paper.pdf) · [Source](paper.tex) · [Lean library](../../formal/LocalPollard.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

Let $P,Q$ be densities bounded by one on the unit cube with masses $p,q$. Suppose $0\le T\le1$ has average at least $a$ on every translate of a cube of side $h$ contained in the double cube. For ordinary addition write
$$
J=\iint P(x)Q(y)T(x+y)\,dx\,dy,\qquad F(p,q,a)=\max_{0\le z\le\min(p,q,a)}z(p+q+a-1-z).
$$
The infimum of $J$ differs from $F$ by $O_d(h)$. On the line $J\ge F-4h/9$. The sharp asymptotic upper bound for $(F-J)/h$ is $(51\sqrt{17}-107)/1024$ over all meshes and $1/16$ over reciprocal integer meshes. There is a uniform formula with four pieces as a function of the fractional part of $1/h$. At either extremum the two inputs approach a common indicator. On the face $F(1-p,1-q,a)=0$ the normalized upper bounds have errors $O(h)$ and there is a quantitative stability estimate.

## Verification

The 80 modules of `LocalPollard` use Mathlib and the interval and weak limit results in [Preprint 281](../angular-ranks/README.md). All the following names are in the namespace `LocalPollard`.

- `pollard_any_uniform` proves $F\le J+3h$ for actual measurable inputs on the line. `pollard_uniform` replaces $3$ by $2+a$ for $nh=1$. `periodic_attain_inv` and `drift_loss` give exact attainment and a fixed-parameter example. `Marginals.sharp_lower` gives the integrated lower bound for weak limits of the reflected arrays under the convergence hypotheses of `Marginals`.
- `PeriodicScore` computes and optimizes the two scalar envelopes. `ArcReal` realizes them by measurable arcs and computes the translated test integrals. `PhaseFold.prescribed` proves the exact minimum of $J$ for arbitrary prescribed $p,q$ and prescribed period mean $a$ when $T$ is periodic. No periodicity is imposed on $P,Q$.
- `PhaseFold.exact_bounds` proves the two-sided first-order estimate with error $O(h)$ for all targets of period $h$. `PhaseFold.short_bounds` proves the corresponding estimate for one arc per shorter period $(n+\theta)^{-1}$ with $h=1/n$. The score suprema are taken over actual densities, phases and admissible test levels.
- `MeshWitness` proves the four scalar branches, the minimum and maximum of their joint profile, and the lower bounds by measurable witnesses for every real mesh, including the resulting bounds for the liminf and limsup of the unrestricted optimum.

The sharper finite error $4h/9$, the higher-dimensional theorem, the upper bound for arbitrary shorter-period targets, the unrestricted asymptotic upper bounds and the stability statements are proved in the paper. These parts are outside the present Lean coverage.

From the repository root, run

```sh
lake build LocalPollard
lake env lean -t0 -DwarningAsError=true papers/local-pollard/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/local-pollard/Audit.lean
lake env leanchecker -v LocalPollard
lake env leanchecker -v --fresh LocalPollard
```

Run pdfLaTeX three times in the paper directory to resolve cross-references.
