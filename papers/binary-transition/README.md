<!-- 336 probability -->
# Sections of the Boolean cube under bounded conditional bias

AxelHu, with Codex · Preprint 336 · [Paper](paper.pdf) · [TeX](paper.tex)

An event occupies at most a $2^{-\gamma m}$ fraction of every $m$-dimensional coordinate face, for every choice of the fixed signs. A law $P$ on $n$ signs has conditional means in $[-r,r]$ given all the other signs, where $0\le r<1$. How large can the event probability be?

The universal exponent $\kappa(\gamma,r)$ is the infimum of $-n^{-1}\log_2 P(E)$ over all dimensions, all such laws and all nonempty admissible events. For $0<\gamma\le1$, Theorem 1.1 gives

$$
\gamma-\kappa(\gamma,r)\asymp\min\{\gamma,r\sqrt{\gamma}\}.
$$

Write $x=r/\sqrt{\gamma}$. As $\gamma$ tends to zero the ratio $\kappa/\gamma$ tends to one exactly when $x$ tends to zero. It stays bounded below by a positive constant exactly when $x$ stays bounded, and tends to zero exactly when $x$ tends to infinity. For $r\le1/2$ the ratio is at least $c\exp(-Cx^2)$. For large $x$ the connected sets on a binary tree in Section 5 give an upper bound $C\exp(-c(x^2\ln x)^{1/3})$ for every $r<1$. The exact large-$x$ rate remains open.

The argument starts from [Section 3 of Exact overlaps for quasi-Bernoulli sources](../dependent-overlaps/). Here the optimization ranges over all finite laws satisfying the conditional bound. [Optimal probabilities under product section bounds](../section-programs/) treats the separate problem of optimizing for a specified source.

## Formal scope

[Lean source](../../formal/BinaryTransition.lean) · [Statements](Statement.lean) · [Axiom audit](Audit.lean)

The theorem `BinaryTransition.binary_section_bound` proves the finite probability bound underlying both terms of Proposition 3.1. In bits put

$$
a=-\log_2(r+(1-r)2^{-\gamma}),\quad B=1-\gamma,\quad
D=1-\log_2(1+r^2),\quad v=\max\{D-a,B\}.
$$

For any finite set of coordinates, a strictly positive normalized probability table, the single-site conditional lower bounds $(1-r)/2$, and the cardinality bounds on all faces, it gives $P(E)\le 2^{-nR}$, where

$$
R=\max\left\{a\exp(-B/a),\frac{a+v-B}{2}\exp\big(-(v-D+a)/a\big)\right\}.
$$

The event may be empty. The conditional lower bounds are cross-multiplied in `DependentOverlaps.Reveal.Minorizes`. The code imports `DependentOverlaps.Reveal.Direct` for the random reveal inequalities. It derives the entropy cap at each layer from the actual face counts, proves the conditional collision estimate and the induction in (6), and converts the combined bound from natural logarithms to bits.

The limiting interpretation, thinning, the near-uniform estimate, the central levels and the connected tree construction are proved in the paper.

## Verification

The [standard-library checks](../../tools/check_binary_transition.py) verify the three-bit example, central binomial levels, residue bounds and the tree law on sixteen signs. They also check how the three cases in Section 5 select fresh positions and how many are left. The small tree profiles test the combinatorics only. The probability estimates for sufficiently large depths use the proof in Section 5. [Reference output](checks_expected.txt).

From the repository root with Lean 4.29.0, run

~~~sh
lake build BinaryTransition
lake env lean -t0 -j1 -DwarningAsError=true papers/binary-transition/Statement.lean
lake env lean -t0 -j1 -DwarningAsError=true papers/binary-transition/Audit.lean
lake env leanchecker -v BinaryTransition
python3 -B tools/check_binary_transition.py | cmp - papers/binary-transition/checks_expected.txt
cd papers/binary-transition
for pass in 1 2 3; do pdflatex -no-shell-escape -halt-on-error paper.tex; done
~~~
