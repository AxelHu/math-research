# Absolute Cesàro transfer for inverse branch sums

[Paper](paper.pdf) · [TeX](paper.tex) · [Reader statements](Statement.lean) · [Axiom audit](Audit.lean) · [Lean entry](../../../formal/SliceOscillations/Transfer.lean)

This supplement to [Preprint 194](../paper.pdf) takes the interval law
from [Inverse branch offsets and the distribution of counts on rotating slices](../averages/paper.pdf)
as its starting point. All the new Lean modules are in
[SliceOscillations.Transfer](../../../formal/SliceOscillations/Transfer).

For a fixed real integrable mark on the angle-offset product, sum its
values over **every** inverse word with weight $(125/169)^n$.
Subtract the projection density at the observation times the integral
of the mark on the rotated tail section. The Cesàro means of the
absolute discrepancies tend to zero for almost every angle and almost
every real offset. Taking the compact incidence graph of the projected
attractor gives the actual count, with every overlapping address retained.

## What is verified

* `Period.all` extends the interval law from one half-turn to Lebesgue
  typical real angles. The full set is common to all bounded closed
  intervals.
* `Affine.change_variables` and `Words.conservative` treat all branches
  on the infinite reference space. `Hopf.weak` transports the threshold
  with the error, and `Closure.absolute` supplies the local convergence
  criterion.
* `Compact.all`, `Period.angles` and `Hits.actual` prove the exact-hit
  case directly, using an error majorant of integral twice the excess
  area. This argument does not divide by the projected density.
* `Main.marked` proves the signed result for a fixed integrable
  representative. `Main.windows` handles arbitrary fixed measurable
  windows of finite area. `Main.on_line` specializes to an integrable
  test on the real line. The full set can depend on the test.
* The paper proves the additional unaveraged joint $L^1$ conclusion
  and uniform norm convergence on compact families of one-variable
  tests. Those norm conclusions are outside the Lean statements here.

The proof of the Cesàro result uses the inverse interval theorem.
The input on any fixed interval is ordinary convergence. No assumption
on the boundary measure of a moving section is imposed.

## Reproduction

From the repository root, use the existing toolchain and
dependencies.

```sh
lake build +SliceOscillations.Transfer
lake env lean -DwarningAsError=true papers/slice-oscillations/transfer/Statement.lean
lake env lean -DwarningAsError=true papers/slice-oscillations/transfer/Audit.lean
lake env leanchecker -v SliceOscillations.Transfer.Positive \
  SliceOscillations.Transfer.Hopf \
  SliceOscillations.Transfer.Closure \
  SliceOscillations.Transfer.Affine \
  SliceOscillations.Transfer.Words \
  SliceOscillations.Transfer.Cover \
  SliceOscillations.Transfer.Sections \
  SliceOscillations.Transfer.Tests \
  SliceOscillations.Transfer.Unions \
  SliceOscillations.Transfer.Error \
  SliceOscillations.Transfer.Compact \
  SliceOscillations.Transfer.Reflection \
  SliceOscillations.Transfer.Period \
  SliceOscillations.Transfer.Graph \
  SliceOscillations.Transfer.Hits \
  SliceOscillations.Transfer.Marks \
  SliceOscillations.Transfer.Dense \
  SliceOscillations.Transfer.Majorant \
  SliceOscillations.Transfer.IntegralMarks \
  SliceOscillations.Transfer.AllMarks \
  SliceOscillations.Transfer.Main \
  SliceOscillations.Transfer
```

The checker command explicitly selects every new module. It imports
the existing dependencies. The independent reader statements and the
audit are compiled separately.

The [finite experiment](finite.py) requires Python 3 and the standard
library. From this directory run

```sh
python3 finite.py | diff -u finite.txt -
```

It uses four rational unit phases, levels zero through two and a signed
step function whose sections vary with angle. Direct Gaussian-word
enumeration and repeated single-level transport give the same signed
jumps on the integer output grid. Exact interval sweeps check preservation
of the signed integral and contraction of the absolute integral.
The [reference output](finite.txt) describes these finite experiments.
It makes no assertion about convergence rates or angular quadrature.
