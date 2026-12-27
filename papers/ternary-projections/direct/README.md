# Two direct proofs for integer projections

[Paper 345](../README.md) · [Block proof](BlockTests.lean#L451) · [Grid proof](GridLift.lean#L329) · [Dependency checks](AuditRoutes.lean#L48) · [Reproduce](#verification)

Let $(u_i,v_i)_{i\ge 0}$ be independent uniform pairs in $\{0,1\}^2$. For $p,q\in\mathbb Z$, let $\mu$ be the law of

$$
 Z=\sum_{i\ge 0}(pu_i+qv_i)3^{-i-1}.
$$

Write $A_n=\sum_{i<n}(pu_i+qv_i)3^{n-1-i}$, $H_n=H(A_n)$, $G_n=H(A_n\bmod 3^n)$ and $\chi=\log_2 3$. Entropies are in bits. Reversing a finite sequence of digit pairs preserves its uniform law. Thus taking the first digit to be most significant gives the same entropies as the integer histograms in the paper.

Both proofs give

$$
 \lim_{r\downarrow 0}\frac{\log\mu(B(z,r))}{\log r}
 =\dim_H\mu
 =\lim_{n\to\infty}\frac{H_n}{n\chi}
 =\lim_{n\to\infty}\frac{G_n}{n\chi}\le 1
 \quad\text{for }\mu\text{-almost every }z.
$$

The Lean conclusion `Ball.Hausdorff` includes equality of the lower and upper Hausdorff dimensions and a Borel full-measure set attaining that dimension. Signed coefficients, axes and the point mass $p=q=0$ are included. This treats rational directions in integer coordinates. The real-direction classification is in [the main development](../../../formal/TernaryProjections/Recovery.lean#L1350).

## Shared estimates

Put $S=|p|+|q|$ and $C=2S+1$. The [series decomposition](TriadicBase.lean#L83) gives $3^n Z=A_n+Z\circ\sigma^n$ and $|Z|\le S$. Subadditivity gives [the full-label limit](TriadicBase.lean#L116). Given a residue, at most $C$ whole labels are possible, so the [residue limit](TriadicBase.lean#L128) is the same. There are only $3^n$ residues, which bounds the common limit by one. What remains is to identify it with the local dimension of the scalar law.

## Proof by independent block tests

Fix $k\ge1$ and a reference sequence. Compare an independent sample with it over $m$ disjoint blocks of $k$ digits each.

* Matching the $m$ block labels exactly puts the sample [inside the ball](BlockTests.lean#L277) of radius $C3^{-mk}$.
* Conversely, inside this ball the difference $d_i$ of the two integer prefixes at each boundary $ik$ satisfies [the bound](BlockTests.lean#L294) $|d_i|\le 2C$. The difference of block labels is $d_{i+1}-3^k d_i$. Allow each block to choose its own two boundary differences independently of the adjoining blocks. The relaxed tests [include the ball](BlockTests.lean#L317). Conditional on the reference, their probabilities multiply.
* Fix the new word $v$. It can pass the relaxed test against at most $N=(4C+1)^2$ distinct **reference labels**. Many reference words can give a single label.

Let $a(w)$ be the mass of the label of a reference word $w$ and $b(w)$ its probability of a hit. Averaging over $w$ and grouping words with equal label gives $\mathbb E[b(w)/a(w)]\le N$. Indeed, for each fixed $v$, a label contributes at most one after division by its mass. The logarithm inequality gives the [list estimate](BlockTests.lean#L211)

$$
 H_k-\log_2 N\le \mathbb E[-\log_2 b(w)].
$$

This controls the **mean** information of the relaxed test. The exact test has mean $H_k$. For fixed $k$, apply the [ergodic average](BlockTests.lean#L116) under the $k$-step shift to both tests. At each dyadic radius, [bracket the ball](BlockTests.lean#L384) using two successive block counts. The normalized loss is at most $\log_2 N/(k\chi)$, which vanishes as $k$ grows. The [dimension conclusion](BlockTests.lean#L432) passes from dyadic scales to all positive radii.

## Proof by a triadic grid

This implements Appendix C. Use the fractional part of $Z$ to realize the circle on $[0,1)$. Its law $\nu$ is [ergodic](TriadicLaw.lean#L60) under tripling modulo one. Half-open intervals handle grid endpoints, including atoms. The level-$n$ circle cell has index

$$
 (A_n+\lfloor Z\circ\sigma^n\rfloor)\bmod 3^n.
$$

The [terminal carry identity](TriadicLaw.lean#L73) holds pointwise. The [prefix and tail law](TriadicLaw.lean#L230) is the product of the prefix law and the original scalar law. Given either the circle cell or the residue, there are at most $C$ choices of the other. Consequently the [circle entropy differs from $G_n$](TriadicLaw.lean#L286) by at most $\log_2 C$. A [finite-partition information theorem](PartitionNames.lean#L213) on the source, applied to the pulled-back grid, gives [almost sure convergence for circle cells](TriadicLaw.lean#L291).

Write $L_n$ for the mass of the sampled half-open line cell of length $3^{-n}$, $J_n$ for its circle mass and $P_n$ for the mass of the ball of radius $3^{-n}$ at the sample. For $\delta>0$,

$$
 \Pr(L_n<\delta J_n)\le C\delta,\qquad
 \Pr(L_n<\delta P_n)\le 6\delta.
$$

The [first bound](GridLift.lean#L116) counts lifts. For the second, the ball meets at most three cells. The chance that either neighbor has mass greater than $L_n/\delta$ is [at most $2\delta$](GridLift.lean#L136). Applying this at $3\delta$ when $3\delta\le1$, and using the trivial bound otherwise, gives the [ball bound](GridLift.lean#L229). With exponentially decreasing $\delta$ the exceptional probabilities are summable. The comparisons therefore cost zero in the limit. [Interpolation](GridLift.lean#L297) and the [local dimension criterion](GridLift.lean#L321) finish the proof.

## Verification

From the repository root with the pinned Lean 4.29.0 dependencies, run

```bash
lake build TernaryProjections
bash papers/ternary-projections/direct/verify.sh
```

The [script](verify.sh) compiles five modules and the audit in a fresh directory. It checks 232 declarations, including 184 proof constants, and prints 34 entry types and their axiom lists. The only permitted axioms are `propext`, `Quot.sound` and `Classical.choice`. The final step replays the audit module and its import closure with `leanchecker --fresh`.

The two end theorems share the series, finite entropy estimates and general measure-theoretic lemmas. The [dependency test](AuditRoutes.lean#L64) checks their transitive dependencies separately. Each must use key lemmas of its own proof and avoid the other proof's exclusive modules. Both must avoid eight earlier results, including the stationary similarity formula and the earlier scalar dimension identification. This checks proof dependencies even though the modules containing those results are available through imports.
