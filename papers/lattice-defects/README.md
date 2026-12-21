<!-- 333 probability -->
# Phase weights and boundary effects for free squares of the multiplication shift

AxelHu, with Codex · Preprint 333 · [Paper](paper.pdf) · [TeX](paper.tex) · [Finite checks](checks/) · [Lean coverage](Coverage.md) · [Statements](Statement.lean) · [Audit](Audit.lean) · [Library](../../formal/LatticeDefects.lean)

The free ensemble counts each admissible square once and charges exactly the translated windows contained in that square. The multipliers are coprime integers $2\le p<q$. A diagonal word of length $N$ determines a square of side $N$.

## Results and hypotheses

| Sections | Result | Hypotheses and limits |
|---|---|---|
| 1–2 | A three-by-three example gives odds 16 where the partial-exterior kernel gives 2. The one-site and two-by-two limiting marginals in that proposal are incompatible for positive nonconstant weights. | The comparison uses the total-energy ensemble in [Friedland, version 1](https://arxiv.org/pdf/2612.21022v1#page=12). |
| 3 | Theorem 1 gives the partition function and the center law up to exponentially small errors on finitely many residue classes. The coefficients include both a northeast series and a southwest correction. | The finite-range factors are in $[0,1]$ and the configurations maximizing every factor form a nonempty proper subshift. Zero weights are allowed. |
| 4–5 | A single optimal endpoint gives a fixed-point limit. Two optimal endpoints give explicit symbolic masses. Two strictly positive finite-range examples separate center oscillation from partition-function oscillation. | The two endpoint configurations project to the same circle point. The two oscillation examples use $p=2,q=3$. |
| 6 | An interior pattern absent from the maximizing set forces $\gg_\delta N^{2-\delta}$ losses for each $\delta>0$. Positive extra weights of log oscillation $O(N^{2-\eta})$ for fixed $\eta>0$ preserve center support. | Theorem 3 uses the same compatible maximizing patterns as Theorem 1. The extra weighting need not preserve their relative masses. |
| 7 | For two and three, every one-site log weight reduces to three bulk values and four boundary words. In the flat case arbitrary joint weighting of the two binary words preserves the uniform center limit. | The smaller-base boundary conclusion also holds for all the coprime pairs in Section 1. |
| 8 | Theorem 5 controls two ternary windows and common low digits given the entire binary words. Section 8.3 gives sharp strict thresholds for information about a fixed and a growing central word. Section 8.4 gives a necessary test for zero entropy. | The thresholds with no low digits leave equality open. The entropy test assumes an invariant subsequential limit and takes the size limit first. |
| 9 | Theorem 6 gives the uniform center limit for a bounded sum of squared oscillations of the position-dependent ternary log weights, including homogeneous oscillations of order $N^{-1/2}$. | Arbitrary joint binary weights may be present. The result is uniform for a fixed square-sum bound. |
| 10 | Theorem 10 gives a constant zero center limit and the scaled partition sum in a logarithmic cooling regime. | The potential varies with $N$. The specified extremal digit, denominator and two $O(1/N)$ bounds are essential hypotheses of the proof. |

The general fixed nonconstant ternary field remains open. The model-specific conclusions leave the Furstenberg measure conjecture open.

## Inputs

The proof of Lemma 2 uses the disjoint-square construction at the end of the proof of Lemma 2 in [A bounded remainder for entropy and Fourier coefficients of circle multipliers](../bounded-remainder/paper.pdf) and Theorem 4 of [Fast returns force rational atoms for circle multipliers](../return-entropy/paper.pdf). The prescribed radius in the packing argument is important. Section 6.1 derives the equivalent integer-rectangle statement separately.

The other external inputs are the topological theorem from [Furstenberg, Part IV](https://mathweb.ucsd.edu/~asalehig/F_Disjointness.pdf#page=47) and the rational linear forms case of the $S$-adic Subspace Theorem in [Evertse, Theorem 1.1](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf). The estimates using this theorem do not give effective starting sizes.

## Verification

Run these commands from the directory containing this file. The checks require Python 3.10 or later and use only its standard library. Use a normal interpreter with assertions enabled. The paper needs pdfLaTeX with the standard AMS, Latin Modern, microtype, geometry and hyperref packages.

~~~sh
python3 -B checks/check_squares.py
python3 -B checks/check_defects.py
python3 -B checks/check_boundary_words.py
python3 -B checks/check_boundary_temperature.py
for i in 1 2 3; do pdflatex -interaction=nonstopmode -halt-on-error paper.tex; done
~~~

- [Square checks](checks/check_squares.py) enumerate via the two adjacency matrices, check endpoint bounds by rational arithmetic, and verify the corner and oscillation examples.
- [Defect checks](checks/check_defects.py) test the geometric row estimate, southwest bounds and the reserved columns for changing thresholds.
- [Word checks](checks/check_boundary_words.py) reconstruct the edge words, conditional weights and sample window counts.
- [Temperature checks](checks/check_boundary_temperature.py) test ternary subdivision and enclose finite probabilities by summing over sparse deviations.

Section 11 explains the finite enclosures.

## Lean coverage

The nine modules of `LatticeDefects` prove the near-quadratic counting argument in Section 6 on actual circle arrays, including the passage from marked sites to loss anchors. They use the one-generation packing statement, the polygon estimates from the return bounds and the hypotheses relating the symbolic model to marks. These inputs, the finite-volume expansion and the boundary laws retain their written proofs. See [the correspondence](Coverage.md) for the precise inputs.

From the repository root run

~~~sh
lake build LatticeDefects
lake env lean -t0 -j1 -DwarningAsError=true papers/lattice-defects/Statement.lean
lake env lean -t0 -j1 -DwarningAsError=true papers/lattice-defects/Audit.lean
lake env leanchecker -v LatticeDefects
~~~
