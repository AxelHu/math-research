<!-- 280 probability -->
# Information and resampling given the entire exterior

AxelHu, with Codex · Preprint 280 · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/OuterEntropy.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

For a stationary field on $\mathbb Z^d$ with a countable alphabet, reveal every symbol outside a cube, together with an invariant companion field. How surprising is the hidden word? Its conditional information per site converges almost surely and uniformly over cubes at distance at most a fixed multiple of their side length. The limit is the invariant conditional expectation of a one-site information variable. It may be random or infinite. Under integrability, the maximal absolute error also tends to zero in mean. Section 3 treats more general windows under volume, counting and boundary hypotheses.

The second theorem characterizes positivity of all single-site conditional probabilities by exponential bounds for tests of resampled coordinates. The test may depend on the exterior and must satisfy the bound in the definition in Section 1.2 on every marked subcollection and every fixing of the other coordinates. For each spacing one can first restrict to a single event of arbitrarily high probability. The exponent works for every spacing. Section 6 explains why the event cannot in general be chosen independently of the spacing.

## Lean coverage

* [Simultaneous restriction](../../formal/OuterEntropy/Pruning.lean) constructs one measurable subset of an event with a prescribed bound on mass loss. Almost surely on the retained set, all the countably many conditional expectations are at least their specified summable thresholds. This argument allows incomparable observation fields.
* [Last crossings](../../formal/OuterEntropy/LastCrossing.lean) gives the finite and countable bounds for decreasing observation fields. The countable result takes a limit of finite horizons.
* [Brackets](../../formal/OuterEntropy/Brackets.lean) constructs the two aligned lengths and fits intervals and cubes between their translates. [Lattice counts](../../formal/OuterEntropy/CubicCounts.lean) bounds translated differences and numbers of admissible starting points.

The almost-sure and mean convergence arguments, probabilistic applications, resampling equivalence, necessity and counterexamples are proved in the article.

## Verification

From the repository root with the pinned toolchain, run

~~~sh
lake build OuterEntropy
lake env lean -j1 -DwarningAsError=true papers/outer-entropy/Statement.lean
lake env lean -j1 -DwarningAsError=true papers/outer-entropy/Audit.lean
lake env leanchecker -v OuterEntropy
cd papers/outer-entropy
for pass in 1 2 3; do pdflatex -halt-on-error paper.tex; done
~~~
