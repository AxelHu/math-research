<!-- 317 geometry -->
# Critical images of products with finitely generated families of profiles

[Paper](paper.pdf) · [Source](paper.tex) · [Lean library](../../formal/ProfileRigidity.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

## Result

Let $X$ come from a strongly separated real analytic iterated function system on an interval, with nonvanishing derivatives, a uniform contraction bound, and no common analytic coordinate making all branches similarities. Branches may reverse orientation. A $C^1$ change of coordinate on the first set is allowed. Write $s=\dim_H X\in(0,1)$, $t=1-s$, and $\mu=\mathcal H^s|_X$.

Let $\nu$ be a probability carried by a compact set $Y$ on the line. At scales $r$ tending to zero, cover all but $o(1)$ mass by at most $C r^{-t}$ disjoint Borel pieces $Q\subset Y\cap(c_Q+r[-L,L])$. Condition on each positive-mass piece, subtract $c_Q$ and divide by $r$. Denote the resulting probability by $\beta_Q$.

Theorem 1.1 uses a single joint weak limit

$$
\sum_Q \nu|_Q(dy)\,\delta_{\beta_Q}(d\beta)
\longrightarrow \nu(dy)\,\mathcal D_y(d\beta).
$$

For almost every original point $y$, require finitely many compactly supported distributions $D\ne0,\alpha_1,\ldots,\alpha_m$ such that

$$
D*\beta=\sum_{j=1}^m \alpha_j*A_j(\beta)
\qquad\text{for }\mathcal D_y\text{-almost every }\beta .
$$

The coefficients are pure point complex measures. Their total variations and atom locations are bounded in common for this $y$. All data and bounds can change with $y$. The condition includes arbitrary finite lists of probabilities at each point and countable mixtures of bounded translates of a finite list. Corollary 1.2 gives the simpler test using just the weak limit of $\sum_Q\nu(Q)\delta_{\beta_Q}$.

Under these hypotheses, every real $C^1$ map $P$ near $X\times Y$ satisfies

$$
P_*(\mu\times\nu)\perp dx.
$$

This also holds for every input absolutely continuous with respect to the product. If $\mathcal H^t|_Y\ll\nu$, then $P(X\times Y)$ has length zero. Addition gives the convolution and sumset cases.

## Reading the proof

- Section 2 derives a signed renewal law, an exact first-passage law, and the local limit of rescaled differences. A compact injective part of an observation with a nonzero absolutely continuous component would give stationary configurations of complete copies at every large dyadic scale. The joint intensity allows conditioning on a single output before choosing the distributions.
- Section 3 distinguishes fixed translations from the atom positions seen in one realization. The latter group is used to obtain arbitrarily wide gaps. A typical individual copy has zero Hausdorff overlap with all its nonzero translates simultaneously.
- Sections 4 and 5 prove a Fourier pairing estimate, select common carrier frequencies and separate identities across gaps. The scale of one numbered copy has a density jointly with its history relative to the stationary history law times length. No independence between different copies is assumed.
- Sections 6 and 7 obtain one deterministic relation valid for almost every realization under the fixed conditional law. A second cut at the original positions isolates a nonzero positive measure. The argument covers countably many atoms in a bounded segment and distributions of zero mean.
- Section 8 constructs partitions for which the conditional criterion applies even though the marginal one fails. Another example shows that a continuum of smooth profiles can violate the conditional hypothesis for the chosen pieces. It leaves the image question in that example open.

## Related work and proof status

The coordinate and transfer arguments follow [Preprint 292](https://github.com/AxelHu/math-research/tree/4d29ddc2cd2fa7acde448c563d3d424103bc24f8/papers/derivative-decay). The covering condition in [Preprint 308](https://github.com/AxelHu/math-research/tree/8346c372c6255ce2641a9bf053181a61c422bb01/papers/critical-nullity) uses windows of scales. Here a single sequence suffices under the profile condition. [Preprint 314](../flat-endpoints/README.md), *Critical sums, flat endpoints and smooth realizations*, treats endpoint hypotheses with general regular first sets. The compact-sheet and outer-length arguments are included here.

## Verification

The six Lean modules including the root establish the algebraic and separation steps of Sections 6 and 7.

- `descendCommonKernelOn` descends a simultaneous nonzero annihilating column through an injective map of integral domains. There may be infinitely many rows. `existsReductionWithCancellation` chooses one maximal independent family and a common denominator for all the columns, even over a module with torsion. It handles the empty independent family too.
- `SourceGaps.cut_expansion` cuts by source position between two gaps after the coefficients have been fixed. The pointwise equations are supplied on the uncut orbit. The proof uses the sum of the two propagation bounds and imposes no bound on the radii of the generating distributions at this step.
- `noPositiveOrbitRelation` combines the reduction and cut with the positive total mass of a retained profile whose source is at the origin. The inputs include the analytic segment witnesses, the algebraic embeddings and the uncut orbit with its local equations. The nonzero factors need not have nonzero total mass.

The construction of these data, the stopping and renewal laws, analytic estimates, Fourier identities, measure-theoretic application and null image result are proved in the paper.

From the repository root with the pinned Lean 4.29.0 toolchain, run

~~~sh
lake build ProfileRigidity
lake env lean -t0 -DwarningAsError=true papers/profile-rigidity/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/profile-rigidity/Audit.lean
lake env leanchecker -v ProfileRigidity
lake env leanchecker -v --fresh ProfileRigidity
~~~

Run pdfLaTeX three times in the paper directory to resolve cross-references.
