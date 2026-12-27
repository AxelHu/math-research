<!-- 345 geometry -->
# An isolated minimum and effective dimension bounds for projections of the ternary Cantor product

[PDF](paper.pdf) · [TeX](paper.tex) · [Lean](../../formal/TernaryProjections.lean) · [Theorem audit](Audit.lean) · [Two direct proofs](direct/README.md) · [Verification](#verification)

Let $X,Y$ be independent copies of a random variable with independent fair binary digits in base three. Write $D(p,q)$ for the Hausdorff dimension of the law of $pX+qY$ for a nonzero real pair $(p,q)$. The usual middle-thirds Cantor variables are $2X$ and $2Y$. Put $\chi=\log_2 3$.

* The coordinate value is $1/\chi$. Elsewhere the least value is $3/(2\chi)$, attained exactly when $|q/p|$ is an integral power of three. A short argument with one hidden bit gives $D\ge(17-3\chi)/(8\chi)$ above these two values.
* **The third smallest dimension is $D(1,2)$.** It occurs exactly for $|q/p|=2\cdot3^k$ or $3^k/2$, with $k\in\mathbb Z$. In every other direction apart from the first two classes, $D>0.9718$. The proof uses seven conditional entropy calculations on at most five pairs of bits. It leaves the next value open.
* A strict drop below one occurs exactly for rational directions. Section 9 gives deductions of this qualitative distinction from earlier results. The quantitative bounds concern the first three isolated values and the deficit below one.
* For integers $p,q$ with $S=|p|+|q|>0$, choose $r\ge1$ with $27^r\ge16S$ and put $T=2^{41r+7}$. Then $1-D\ge 1/(T\ln 3)$. All block lengths $n>T\ln(2S+1)$ recover the correct kernel. The least such $r$ gives a sufficient length of order $S^9\log(2S+1)$. This bounds word length. Computing an entire histogram can take exponential time in that length.

## A short example

For the normal $(1,2)$ the four equiprobable digits are $0,1,2,3$. At length **2** the labels 03 and 10 agree. At length **3** the last increment of the full entropy proves a dimension drop. Only at length **12** does the full block mean drop below one in dimension units. At this length the increment bounds give

$$
0.969675104952 \le D(1,2) \le 0.969675116302 .
$$

This agrees with the more precise computation in [Hare, Hare, Morris and Shen, Table 1](https://arxiv.org/pdf/1810.00201#page=20). The example separates the three thresholds. Appendix B proves that the increment interval here has width at most $2^{-n}/\chi$.

## Finding the proofs

The [stationary similarity formula](../../monographs/exact-overlaps/README.md) identifies the limiting score with the dimension of the orthogonal image measure. In the formula the line is the **kernel** of the projection. The other competitor is the full plane with score one. The proof identifies both ternary series pointwise and transfers dimension from the orthogonal projection to the scalar image. The [scalar classification](../../formal/TernaryProjections/Recovery.lean#L1350) tests $p,q$ directly, including vertical directions, negative signs and all integral powers of three. The [third-value theorem](../../formal/TernaryProjections.lean#L737) completes the classification for the same scalar law.

| Paper | Question | Lean statements |
| --- | --- | --- |
| §1 | How do the random series give the scalar law? | [Word law](../../formal/TernaryProjections/Recovery.lean#L1153) · [Series](../../formal/TernaryProjections/Recovery.lean#L1160) · [Image law](../../formal/TernaryProjections/Recovery.lean#L1205) · [Transport](../../formal/TernaryProjections/Recovery.lean#L1210) · [Classification](../../formal/TernaryProjections/Recovery.lean#L1350) |
| §§1–3 | Which dimensions are isolated? | [Dimension input](../../formal/TernaryProjections/Isolation.lean#L690) · [Minimum and uniform gap](../../formal/TernaryProjections/Isolation.lean#L1028) · [Strict drop](../../formal/TernaryProjections/Carries.lean#L664) |
| §2 | When does a finite table determine the answer? | [Height test](../../formal/TernaryProjections/Isolation.lean#L947) |
| §4 | How do the two bounds converge? | [Increment bounds](../../formal/TernaryProjections/Carries.lean#L846) · [Summable widths and little-o bound](../../formal/TernaryProjections/Carries.lean#L869) |
| §5 | Can the winner change back? | [No ties](../../formal/TernaryProjections/Carries.lean#L973) · [Exact switch](../../formal/TernaryProjections/Carries.lean#L1075) |
| §6 | How long can a wrong answer persist? | [One frequency](../../formal/TernaryProjections/Recovery.lean#L1008) · [Loss at every depth](../../formal/TernaryProjections/Recovery.lean#L1087) · [Deficit](../../formal/TernaryProjections/Recovery.lean#L1115) · [Recovery](../../formal/TernaryProjections/Recovery.lean#L1126) |
| §7 | Which lengths occur for $(1,2)$? | [2](../../formal/TernaryProjections/Example.lean#L568) · [3](../../formal/TernaryProjections/Example.lean#L590) · [12](../../formal/TernaryProjections/Example.lean#L626) · [Dimension enclosure](../../formal/TernaryProjections/Example.lean#L612) · [Scalar version](../../formal/TernaryProjections/Recovery.lean#L1374) |
| §8 | How are shifts removed and positions chosen? | [Row shifts](../../formal/TernaryProjections.lean#L320) · [Conditional observation](../../formal/TernaryProjections.lean#L345) · [Three](../../formal/TernaryProjections.lean#L411), [four](../../formal/TernaryProjections.lean#L429) or [five pairs](../../formal/TernaryProjections.lean#L471) |
| §8 | What separates the third value from the rest? | [Seven inequalities](../../formal/TernaryProjections.lean#L170) · [Integer reduction](../../formal/TernaryProjections.lean#L572) · [All lines](../../formal/TernaryProjections.lean#L678) · [Real series](../../formal/TernaryProjections.lean#L737) |
| Appendix A | Can the proof avoid Fourier analysis? | [Finite convolution](../../formal/TernaryProjections/Recovery.lean#L346) · [A second polynomial bound](../../formal/TernaryProjections/Recovery.lean#L521) |
| Appendix B | What can two multiplicities certify? | [Recursion](../../formal/TernaryProjections/Example.lean#L160) · [Geometric width](../../formal/TernaryProjections/Example.lean#L336) · [Both entropy columns](../../formal/TernaryProjections/Example.lean#L549) |
| Appendix C | How does the dimension follow directly from the scalar series? | [Triadic grid](direct/GridLift.lean#L329) · [Independent block tests](direct/BlockTests.lean#L451) |

The first three modules reuse the [quotient search](../../monographs/exact-overlaps/quotients/README.md) and the [second-value criterion and delayed example](../../monographs/exact-overlaps/quotients/second/README.md). Only their imports change to put them in the Lake library. The new proofs are in `Isolation`, `Carries`, `Example`, `Recovery` and the root module. The namespace below `CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed` is `Isolation`. Its subnamespaces `Spectrum`, `FourDigits`, `Scalar` and `ThirdValue` contain the Fourier proof, the four-digit recursion, the real-coordinate statement and the third-value proof, respectively. Use [integer_dimension](../../formal/TernaryProjections/Recovery.lean#L1370) to convert any of the bounds on integer kernels.

## Verification

From the repository root on Linux or WSL with the pinned Lean 4.29.0 toolchain and Python 3.10 or later, run

```sh
lake exe cache get
bash papers/ternary-projections/verify.sh
```

The [script](verify.sh) builds the library with its dependencies, audits the declarations, performs a fresh kernel replay and runs the three Python checks. After an existing build, use `--after-build` to omit the build step, or `--index-only` to omit both the build and the fresh replay. The upstream dimension formula has a substantial import graph.

[Audit.lean](Audit.lean) inspects all eight modules (1,305 declarations, including 1,053 proof constants), prints the types and axiom dependencies of 86 entries and checks the recursive axiom set against `propext`, `Quot.sound` and `Classical.choice`. The example uses integer comparisons checked by the Lean kernel. Repeated squaring with directed rounding encloses both normalized block entropies to width $10^{-16}$ at each length from 1 to 12. The literature comparisons are in the paper. A separate [Lean supplement](direct/README.md) gives two direct proofs of the scalar dimension formula for integer coefficients. [Appendix C](paper.pdf#page=15) gives the grid proof and a short argument by independent block tests. Both work for integer representatives, including negative coefficients and the axes. The classification over all real directions uses the general dimension formula in Section 2. After the library build, run `bash papers/ternary-projections/direct/verify.sh` to check both.

* [Independent interval computation](../../tools/check_ternary_interval.py) uses the histogram recurrence and rational series bounds for logarithms.
* [Seven conditional entropies](../../tools/check_ternary_third.py) recomputes each frequency table with tuple keys and checks the strict gap by integer powers. Its last column is for display only.
* [Finite checks](../../tools/check_ternary_projections.py) cover the 368 signed primitive pairs with maximum absolute entry at most 12, through length 7. All comparisons use integers. The optional `--tables DIR` writes a display table to a new directory.

For the PDF use pdfLaTeX three times in this directory. The archived build uses TeX Live 2023, UTC and `SOURCE_DATE_EPOCH=1798329600 FORCE_SOURCE_DATE=1`.

Axel Hu sponsored the work. AI systems carried out the research, writing and formalization. No human authorship is claimed.
