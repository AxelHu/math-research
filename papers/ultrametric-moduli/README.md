<!-- 330 geometry -->
# Large ultrametric subsets with prescribed moduli of continuity

AxelHu, with Codex · Preprint 330 · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/UltrametricModuli.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

For given dyadic covering bounds, a series test characterizes when every compact metric probability space in the class has pieces of arbitrarily large mass admitting an ultrametric with the prescribed modulus. One product of circles tests every modulus for each sequence of bounds. This gives a quantitative negative answer to [Zindulka, Question 5.8](https://arxiv.org/pdf/1802.08095v1#page=15). A second example has Hausdorff dimension zero.

## Lean coverage

The Lean library covers the expansion argument in Section 3, including the convergence test and the constant in the obstruction bound of Theorem 1.1.

## Formal result

Let μ be a probability measure, A a compact subset of a metric space, and ρ a symmetric distance function on A satisfying the maximum triangle inequality and d ≤ ρ ≤ Dω(d). The code represents ω by an order isomorphism of the real line fixing zero. A modulus on the nonnegative half-line extends by the identity on negative arguments. The scales are indexed from zero, so aₙ = 2⁻⁽ⁿ⁺¹⁾ and Nₙ denotes the corresponding entry of the paper's nondecreasing sequence.

The local geometric hypothesis `LocalDilation` applies to every nonempty compact C of diameter at most aₙ/16. Put

```text
uₙ = ω⁻¹(aₙ/(16D))
tₙ = min(aₙ/64, uₙ/4)
hₙ = (tₙ − tₙ₊₁)/aₙ.
```

On the union of closed tₙ₊₁-balls about C, there must be a map moving points by at most tₙ − tₙ₊₁ whose image is measurable and gains a factor at least (1+hₙ) raised to Nₙ in measure. The map is represented by a total function with no requirements off that neighbourhood. No finite partition or estimate on the neighbourhoods of A is supplied.

* [UltrametricModuli.lean](../../formal/UltrametricModuli.lean) proves `tube_step`. Compactness gives finitely many ultrametric classes. Their separation makes the expanded images disjoint, yielding the full one-step neighbourhood estimate.
* `expansion_obstruction` proves that positive μ(A) forces summability of the terms Nₙ min(1, uₙ/aₙ) and bounds μ(A) by exp(−Θ_N(16D)/256). The proof first subtracts the moving terminal radius, bounds the weighted sums and then lets that radius tend to zero for each fixed partial sum.
* `null_of_divergence` gives μ(A) = 0 when the series diverges. This direct formulation avoids interpreting a divergent real sum as an extended real number.

The coordinate lifts on products of circles, their Haar volume calculation, the construction and covering numbers of the model space, the random partitions for the other direction, and extensions of metrics to closures remain paper arguments. The code treats the compact-set bound before taking the supremum over A.

[Statement.lean](Statement.lean) expands the hypotheses and the series in separate examples. [Audit.lean](Audit.lean) checks every declaration in this one-module library and its transitive axiom dependencies.

## Verification

From the repository root with the pinned toolchain, run

```sh
lake build UltrametricModuli
lake env lean -j1 -DwarningAsError=true papers/ultrametric-moduli/Statement.lean
lake env lean -j1 -DwarningAsError=true papers/ultrametric-moduli/Audit.lean
lake env leanchecker -v UltrametricModuli
```

Build the article with three passes of pdfLaTeX.
