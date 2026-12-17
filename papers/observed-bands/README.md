<!-- 159 geometry -->
# Visibility from every point and moving rows of analytic maps

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/ObservedBands.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

Let $\mu$ be a finite-system self-similar probability of dimension $s>d-1$ in $\mathbb R^d$, $d\ge 2$. Its direction distribution from **each** center has a density with respect to surface measure, continuous in the center in the $L^1$ norm. The conditional laws on rays have exact dimension $s-d+1$ almost everywhere for that distribution. For sets, visible surface area is bounded below uniformly on bounded sets of centers. There is no restriction on overlaps or rotations.

The general analytic image theorem has two conditions: strict dimension inequalities on invariant subspaces and no common row subspace invariant under the connected commutator subgroup. It gives absolute continuity, the conditional dimension, and total variation continuity under local $C^{k+2}$ perturbations for target rank $k$. A singular parameter measure is enough in the averaged band estimate. The paper uses the [dimension formula](../orbit-images), [stopping and conditional estimates](../rotation-bands), [uniform cap and rotation estimates](../tangent-bands), and [Banaji and Yu's sparse spectrum theorem](https://arxiv.org/abs/2606.09743).

## Verification

Lean checks the direction chart's differential, kernel, surjectivity and restriction; a weighted finite exceptional-strip estimate with moving rows using the earlier Schur lemma; averaging with correlated cosets; and the metric argument for passing uniform smoothing bounds to continuity. The manuscript is the proof. These are selected steps, not a formalization of the full argument.

From the repository root:

```sh
lake build ObservedBands
lake env lean -t0 -DwarningAsError=true papers/observed-bands/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/observed-bands/Audit.lean
lake env leanchecker -v ObservedBands
lake env leanchecker --fresh -v ObservedBands
```
