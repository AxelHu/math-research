<!-- 339 geometry -->
# Localized perturbations and the dimension of self-conformal sets on the line

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/LocalizedPerturbations.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

Fix a strongly separated $C^{1+\alpha}$ system on the line whose attractor
has dimension $0<s<1$. Given a nonempty original word $v$ of derivative scale
$A=\|f_v'\|_\infty$, add a map $g=f_v+AH$. We study how the dimension
gain depends on the size and regularity of the normalized difference $H$.
The pressure sums count **all labelled words**, including repeated maps.
At $H=0$ the pressure zero increases while the attractor stays unchanged.

## Results and hypotheses

1. Theorem 1.1 concerns a separate continuous factor problem. Take a word
   of positive Bernoulli probability and alternatives giving pairwise
   distinct analytic source functions. If their target functions agree on
   a set of positive mass for the nonatomic target coding measure, the
   fibers have positive dimension almost everywhere for that measure.
2. Theorem 2.1 assumes $C^1$ smallness of the normalized difference.
   A band on which $\tau\le |H|\le2\tau$ gives a gain bounded below by
   a constant times $A^s$ times the band's original coding mass. For
   nonzero $H$ in a fixed finite-dimensional analytic space the gain is
   comparable to $A^s$, uniformly in the word and the amplitude.
3. Theorem 3.1 combines different displacement magnitudes by ordering
   candidate substitutions by their depths of visibility. If $H$ is bounded
   by $M$ on a fixed complex neighborhood and $0<\eta=\|H\|_I$ is small,
   the lower bound is a constant times
   $A^s/(1+A^s\log(3+\log(M/\eta)))$.
4. Corollary 4.2 gives a real-variable estimate for quasianalytic weights.
   Its stronger bound requires $\log T=o(n)$ in the notation of Lemma 4.1.
5. Theorem 5.1 treats multiple copies with a common profile.
   Corollary 5.2 uses both a relative parameter spacing bound and a
   sublinear logarithmic cost for a suffix where the profile has
   comparable nonzero size. The holomorphic criterion addresses the
   suffix condition alone.
6. Theorem 6.1 adapts [Troscheit's construction](https://arxiv.org/abs/2612.09661v1)
   for a base of two similarities chosen in the proof. For any
   nonquasianalytic weight as specified there, every added copy uses the
   same scalar perturbation with distinct positive amplitudes. The pressure
   zero can be fixed at any $t>s$ while the final dimension is strictly
   between $s$ and $\min(t,s+\epsilon,1)$. No two distinct words agree on
   the entire original Cantor set. The derivative bounds hold for every
   radius, with arbitrary smallness at one prescribed radius.

The complementary analytic dimension formulas are in
[preprint 223](../analytic-overlaps/) and [preprint 246](../distinct-pressure/).
The present paper does not use them.

## What Lean verifies

The library proves the finite selection result of **Lemma 3.2**. Each
candidate has an original start and an arrival depth. `greedy` scans the
list and rejects a candidate if a retained candidate has start distance
less than the word length or depth distance at most the buffer.

- `greedy_spec` proves separation and that each rejection is accounted
  for by a retained candidate. `through_depth` proves that a later batch
  of strictly greater depths cannot change earlier decisions.
- `greedy_count` proves $S^2\le 2RQ$. Here $S$ is the number of distinct
  candidates, $R$ the retained count, and $Q$ the number of ordered
  pairs, including the diagonal, satisfying at least one doubled cutoff.
  The proof assigns two possible reasons per retained candidate and
  counts collisions in the resulting fibers.
- `retained_lower_bound` substitutes $S\ge cpn$ and
  $Q\le Cpn(1+pL)$ to get $R\ge c^2pn/(2C(1+pL))$.
  Take $L=B_N$ in the paper. These two input counts come from the
  paper's probabilistic estimates.

The events that pass the later test on the next $J$ symbols form a further
subset of the retained candidates. That test, the probabilistic estimates,
the dimension arguments and the nonquasianalytic construction are paper proofs.

## Verification

With the repository's Lean 4.29.0 environment and `LocalizedPerturbations`
registered as a library, run from the repository root

~~~sh
lake build LocalizedPerturbations
lake env lean -j1 -t0 -DwarningAsError=true papers/localized-perturbations/Statement.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/localized-perturbations/Audit.lean
lake env leanchecker -v LocalizedPerturbations
~~~

Only Mathlib is imported by the library. The TeX source includes the
bibliography and all six sections. Compile with pdfLaTeX until the
references stabilize.
