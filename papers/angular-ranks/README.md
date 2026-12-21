<!-- 281 geometry -->
# First occurrences of angular ranks and pinned distances

[Paper](paper.pdf) · [Source](paper.tex) · [Lean library](../../formal/TerminalDensity.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

Let $s,t$ be lower dimensions of a source measure and a pin measure on $\mathbb R^d$, where $d\ge 3$. Put $p=d-1$, $q=\min(s,t,p)$ and $k=\lceil q\rceil$. For $2q>p$, the pinned distance laws are absolutely continuous for almost every pin if
$$
                  2s-d-1+k(s+t-d)\ge0 .
$$
At each such pair a small simultaneous decrease in both exponents is allowed. For equal dimensions this gives thresholds strictly below $d/2+1/(2\lfloor d/2\rfloor+4)$. The laws can have oscillating local dimensions at every point.

The proof uses the rank and angular estimates of [Preprint 273](../irregular-pins/paper.pdf) and [Preprint 275](../reflected-pins/paper.pdf). It charges a rank using the first time when its incoming layer has positive mass. Equality then fixes three successive spatial ranks. A common-plane argument at two widths excludes this pattern below full angular rank. At full rank a frequency estimate combines positive packet weights from [Preprint 279](../circle-lists/paper.pdf) with a product estimate for spherical waves at different radii. A signed version of the inequality also recovers the bound $d-s$ on exceptional pin dimension for $s\ge(d+1)/2$, with examples from [Preprint 271](../pinned-marginals/paper.pdf).

## Supplement on high-dimensional pins

[Successive radial resampling for high-dimensional pins](high-pins.pdf) · [Source](high-pins.tex) · [Exact checks](../../tools/check_high_pins.py)

Consider a source of lower dimension at least $s$ with $1<s\le (d-1)/2$. For $d-s<t<d+1-s$, put $r=\lceil t\rceil-1$, $\sigma=(t-d+r)/r$, and $K=r-1+\min(1,(t-r)/\sigma)$. Theorem 2.1 gives absolute continuity at almost every independent pin of a law of lower dimension at least $t$ if
$$
(K+d-1-2s)(s+t-d)\ge 2d-4s.
$$
The conclusion still holds after a sufficiently small simultaneous decrease in both dimension bounds. The same theorem gives a stronger test in part of the range. Theorem 3.1 combines two estimates of the same error. At $s=(d-1)/2$, the latter test permits $t=(31+\sqrt{1201})/20$ in dimension four and $t=(89+\sqrt{641})/28$ in dimension six. These are sufficient values.

The supplement uses the signed rank inequality of the main paper, now in the range $q\le (d-1)/2$. Its radial resampling, middle interval estimate and equality arguments are paper proofs. Run `python3 -B tools/check_high_pins.py` with SymPy to verify the coefficient identities and selected thresholds.

## Verification

The 65-module Lean 4.29.0 library `TerminalDensity` depends only on Mathlib. The reader and declaration audit use the same root import. The rank indices in Lean start at zero.

- [From finite arrays to the first-occurrence inequality](Arrays.md) records the precise hypotheses on the original samples. `LocalAdd.Samples.View.first` gives the full estimate after subsequence extraction. `LocalAdd.Samples.finite_bound` is a direct asymptotic estimate for the original sums without assumed convergence of the layers.
- `Triad.centre`, `Triad.from_start` and `Triad.at_zero` pass from an almost everywhere addition rule to fixed support times. `Ranks.initial` obtains a joint initial vector for all layers.
- `Ranks.first_occurrence` proves the full integral estimate of Section 2. The covered length is the measure of the compact union of the intervals $[u,2u]$ inside the horizon. `Ranks.Gap.coverage` computes the contribution of a complementary interval. `Ranks.primary` and `Ranks.signed` give the two signs of the coefficient.
- `Ranks.Tight.rigid`, `Ranks.Path.boundary` and `Ranks.Path.equality_at` give equality and the piecewise cumulative rates. `Ranks.Path.critical_pair` identifies the dimensions. The early mass equalities and full rank envelopes follow from the scalar information bounds in `Ranks.Path.mass_source`, `Ranks.Path.pin_early` and `Ranks.Path.envelopes`.
- `Ranks.equal_test` verifies the common threshold in all dimensions at once. `Ranks.Path.equal_shape` and `Ranks.Path.high_source_excluded` give the corresponding implications for paths.
- `Row.fill` and `ShortRow.local_fill` give Appendix A on genuine Lebesgue integrals, including the short terminal interval and the earlier input deficit.

The Lean construction of the rank layers starts with finite rows satisfying two vanishing error bounds. The local addition rule and compactness of the marginal primitives are derived. The derivation of the finite rows from distance observations, the information bounds used to recover the two mass profiles, the geometric exclusion of a common plane, the frequency analysis and the resulting absolute continuity statements are proved in the paper.

From the repository root, run

```sh
lake build TerminalDensity
lake env lean -t0 -DwarningAsError=true papers/angular-ranks/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/angular-ranks/Audit.lean
lake env leanchecker -v TerminalDensity
lake env leanchecker -v --fresh TerminalDensity
```

Run pdfLaTeX three times in the paper directory to resolve cross-references.
