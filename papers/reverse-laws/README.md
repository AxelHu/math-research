<!-- 338 geometry -->
# Analytic determination by the reverse law

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/ReverseLaws.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

Let a finite family of real analytic interval contractions have nonvanishing
derivatives and no common fixed point. Use i.i.d. letters of positive
probabilities, adding each letter on the outside. The reverse law is the
distribution of the limiting pre-Schwarzian $F_n''/F_n'$. The paper
uses natural logarithms.

- Theorem 1.1 assumes that no real analytic coordinate makes every generator
  Möbius. A nonzero real analytic functional on a connected neighborhood of
  the support has a uniform power bound for small values **relative to the
  supremum on each cylinder**. A smooth functional is flat at almost every
  point of its zero set for the reverse law.
- Theorem 2.1 includes projective systems. For each fixed number of
  observations, independent conditional on the product map, the mutual
  information with the map is $nh+o(n)$. Here $h$ is the mutual
  information of the first letter with the limiting reverse function.
- Theorem 2.4 assumes nonprojectivity. For each fixed $D>0$, one can
  partition the actual maps of length $n$ into cells of uniform diameter
  at most $e^{-Dn}$ with entropy at most $nh+o(n)$. The proof uses two
  observations, short tail prefixes, a derivative sign, two bins and an
  exceptional revelation. It does not give a decoder from the two
  observations alone. Exponential separation of distinct maps along a
  subsequence implies equality of reverse and random walk entropy rates.
- Theorem 2.5 assumes nonprojectivity as well. Lookahead by $\lfloor Ln\rfloor$ continuation letters with fixed $0\le L<\infty$ contributes
  sublinear conditional information. For fixed $n$, letting the lookahead
  tend to infinity recovers the full residual information about the map.
  The paper makes no assertion that a system with a strict rate gap exists.

The exact single-observation identity was already obtained in
[preprint 223](../analytic-overlaps/) using normalized charts. That paper
also has a dimension-dependent finite report and a recovery result for
rational systems with a generator of rational degree at least two. The
proofs here are self-contained and require no dimension assumption.

## Verification

The paper proves the full results. Lean verifies the **finite jet witness
in Lemma 2.2**. Take $H(x)=x+x^{k+2}$ and real polynomials $P,Q$ of
degree at most $k$. For $0\le j\le k$,
`ReverseLaws.band_coefficients` computes the coefficients of
$H'P-Q(H)$ at $j$ and $j+k+1$ as $p_j-q_j$ and
$(k+2)p_j-jq_j$. The computation derives the first-order expansion of
polynomial composition with its exact divisible remainder.
`ReverseLaws.jet_witness` shows that vanishing of the derivatives through
order $2k+1$ at zero forces $P=Q=0$. This is the test establishing
that the square jet determinant in the manuscript can be nonzero.
Passing to random charts, excluding a polynomial zero set, the analytic
estimates and the information arguments are paper proofs.

The library imports Mathlib only. In the repository's Lean 4.29.0
environment with `ReverseLaws` registered, run at the repository root

~~~sh
lake build ReverseLaws
lake env lean -j1 -t0 -DwarningAsError=true papers/reverse-laws/Statement.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/reverse-laws/Audit.lean
~~~

Compile the standalone `paper.tex` using pdfLaTeX until the references
stabilize.
