<!-- 278 geometry -->
# The optimal quarter bound for low-order dimensions on the line

AxelHu, with Codex · [Paper](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/QuarterGap.lean)

For a finite family of real analytic contractions on an interval, consider
the low-order dimension of the projected reference law. All derivatives
are bounded away from zero, there is no common fixed point, and the
reference satisfies the uniform block condition of Section 1. Exact
overlaps are allowed. [Paper 247](../weighted-spectrum) computes the
answer by an optimization over ergodic sources. Allowing all stationary
sources can increase this value.

At every fixed order strictly between zero and one, the excess is less
than one quarter and can approach one quarter. With an upper bound on
the ratio of exact map entropy to mean logarithmic contraction, Theorem 1.2
gives the sharp profile as a function of position in the interval of
strict excess. The examples tune the true endpoint at each stage. They
have growing alphabets. The theorem concerns suprema and leaves open
attainment with a prescribed finite entropy ceiling.

The proof allocates the available scale to a second source using
the actual mass of each small cell of the first source. An auxiliary
word changes scale for all the allocations. Algebraic specialization
preserves all existing relations and the finite distinctions needed
by the entropy estimate. Compare [Paper 260](../holomorphic-spectra)
for the contact criterion and [Paper 272](../lattice-stationarity)
for commensurable contraction times.

Finite optimization can behave quite differently. For any prescribed
initial number of word lengths, three maps suffice for all those answers
to be one even though the stationary limit and the dimension agree
and are arbitrarily small.

## Verification

The [Lean notes](Lean.md) specify the coverage of the 19 modules,
the [standalone statements](Statement.lean) and the [audit](Audit.lean).
Appendix A is proved for arbitrary finite laws on positive atoms with
its explicit error. The contact and trial arguments have stated
hypotheses. The infinite-source estimates, the passage to algebraic
parameters, the existence of the contacts, and the realizing families
are proved in the paper.

The [independent checks](checks/README.md) use the Python standard
library and include exact rational inequalities and illustrative
finite samples. To reproduce the checks from this directory, run

```sh
python3 checks/profiles.py
python3 checks/window.py
```

Run pdfLaTeX three times on `paper.tex` for cross-references.
