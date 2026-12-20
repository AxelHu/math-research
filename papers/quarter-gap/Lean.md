# Finite projections and the quarter bound

The Lean library **QuarterGap** accompanies *The optimal quarter bound
for low-order dimensions on the line*. Its main unconditional result
is the entire finite projection inequality in Appendix A. The subsequent
optimization is conditional on the existence of the entropy trials
and the rate contacts. The paper proves those hypotheses.

## An explicit finite theorem

[Statement.lean](Statement.lean) states **FiniteWindow.finite_window**
directly for a probability vector on any finite nonempty support and a
pair of real observations $X,Y$. It uses natural logarithms. Take a
window of $k$ bits, with coordinates measured in units of its last mesh.
The hypotheses on the pair are $0\le X<2^k$ and a bound $C2^k$ on the
diameter of $Y$, with $C\ge1$. Arbitrary dependence is allowed. Given
$r\le1$ and $w\ge0$, the theorem computes the duration of the auxiliary
source from each high cell mass and computes the entire error by a
finite maximum of conditional probabilities. It proves a lower bound
for the mean entropy over the $2^k$ actual floor observations
\[
     \left\lfloor X+(1+m2^{-k})Y\right\rfloor,\quad 0\le m<2^k,
\]
after subtracting the allocated cost. The uniform dilation law is
separate from the probability vector on the pair.

The proof decomposes as follows.

- **Law**, **Entropy** and **Bucket** prove the logarithmic mean
  inequality, the information cost of a label, the maximum mass of
  a cell in a duration class and the expected loss from clipping.
- **Cells**, **Collision** and **Shell** count the possible high cells
  and sum the collision probabilities over distance ranges. They
  switch between two distinct mass bounds at the selected duration.
- **Average** and **Window** charge the exceptional samples and remove
  the auxiliary label. The combined cost of the label and the number
  of shells is $2\ln(k+1)$.
- **Grid**, **Transverse** and **Near** prove the geometric estimates
  for the displayed observations. These include a count of all
  dilation parameters giving a collision and treatment of zero
  distance at the last level.
- **Spatial** proves the finite estimate with a supplied conditional
  ball bound and an exceptional set of known probability.
  **Deficit** and **Adaptive** replace the local hypothesis by the
  explicit finite error of Appendix A, evaluated at every sample.

## From finite trials to the envelope

**Telescope** combines a list of entropy increments and proves
**QuarterGap.high_rate**. Its hypothesis **Trial** specifies the
available finite inequalities at each positive tolerance. The
bound on the number of extra scales relative to the initial time
is fixed before the tolerance varies. The functions representing
entropies and costs in this implication are real arrays.

**Contact**, **Peak** and **Bound** derive the two contact bounds,
the optimal envelope, its maximizing relative order, the strict
quarter bound and the identity of the sharp limiting profiles.
**QuarterGap.quarter_from_trials** joins the trial implication and
the contact calculation. **FiniteWindow.contacts** and
**FiniteWindow.profile** are independent formulations of the
scalar conclusions in ordinary real arithmetic.

The library does not derive the entropy trials directly from an
iterated function system. The use of exact dimensionality, passage
between the grid and the spelling, algebraic specialization and
separation, ergodic approximation, existence of the contacts and
the realizing systems in Sections 6 and 7 are proved in the paper.

## Checking

With Lean and mathlib 4.29.0, register the root module in Lake.
From the repository root the commands are

```sh
export LEAN_NUM_THREADS=1
lake build QuarterGap
lake env lean -j1 -t0 -DwarningAsError=true papers/quarter-gap/Statement.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/quarter-gap/Audit.lean
lake env leanchecker -v QuarterGap
```

[Audit.lean](Audit.lean) traverses every imported library declaration,
including generated constants. It rejects local axioms, unsafe
declarations and any transitive axiom outside propositional
extensionality, classical choice and quotients.
