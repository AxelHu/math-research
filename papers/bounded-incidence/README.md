<!-- 337 geometry -->
# Bounded multiplicity, pressure and fluctuations of information

[Manuscript](paper.tex) · [PDF](paper.pdf) · [Lean source](../../formal/BoundedIncidence.lean) · [Statement](Statement.lean) · [Audit](Audit.lean)

At each split of a scale, compare the long label with the pair of short labels.
Every row and column has at most \(K\) positive entries. The joint law can
change with the split. No compatibility between splits is assumed.

- Lemmas 1.1–1.2 and Theorem 2.1 give the one-cut bound, a comparison of
  tilted laws and a locally Hölder continuous pressure gradient for \(q>0\).
  The short pair law may differ from the product by fixed factors.
- Theorem 3.1 requires an exact product marginal. It gives a joint Gaussian
  limit (possibly degenerate), bounded error in the standard deviation
  and a logarithmic cubic remainder in the pressure expansion at order one.
- Section 4 separately assumes bounded distortion and a uniform bound on
  the number of distinct stopped maps meeting a ball at the stopping scale.
  Section 5 uses i.i.d. letters. Its rigidity statement concerns the Rényi
  dimensions including orders zero and infinity.

[Preprint 246](../distinct-pressure/) studies the fixed-length pressure of distinct real analytic maps.
Here the geometric application counts *stopped* maps and imposes an extra
clustering hypothesis. The argument does not invoke preprint 246.

## What Lean checks

`BoundedIncidence.cut_defect` proves the **finite, weighted two-block
inequality** of Lemma 1.1 at every real \(q\ge0\). Take `E` to be the
positive entries of a coupling and `μ` their masses. The maps `row` and `col`
are the projections. `mass col μ` is the actual long law, while `hr₁` and
`hr₂` compare the row marginal to the product of `w` and `v`. The three
tilts `u, t, s` are positive weights. The hypotheses `ht₁, ht₂` compare the
long tilt with the product of the short tilts on each incident entry.
In the manuscript take \(T=2^{B\|s\|}\) and divide the conclusion by
\(\ln 2\). The Lean variable `s` denotes the column weight, whereas the
paper uses \(s\) for the tilt parameter.

`fiber_bounds` proves both bounds on the splitting correction by Jensen's
inequality and monotonicity of powers. This accounts for the single factor
\(|1-q|\log K\), including at order zero. Normalization of the masses is
unnecessary for this finite comparison. The pressure limit, tilted-law
selection, regularity, probabilistic limit theorems, geometric transfer and
rigidity are proved in the manuscript only.

## Verification

The Lean library imports Mathlib only. With the repository's Lean 4.29.0
environment and `BoundedIncidence` registered as a library, run the following commands
from the repository root.

```sh
lake build BoundedIncidence
lake env lean -j1 -t0 -DwarningAsError=true papers/bounded-incidence/Statement.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/bounded-incidence/Audit.lean
```

The audit scans the declarations of the entire one-module library and
checks transitive axiom dependencies. Compile `paper.tex` with pdfLaTeX
until the references stabilize. No external TeX fragments or bibliography
files are required.
