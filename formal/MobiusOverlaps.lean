import MobiusOverlaps.Derivative
import MobiusOverlaps.UniqueSet
import MobiusOverlaps.Transfer
import MobiusOverlaps.MeasureGap
import MobiusOverlaps.InformationTransfer
import MobiusOverlaps.Mixtures
import MobiusOverlaps.ManyTests
import MobiusOverlaps.ConditionalPositive
import MobiusOverlaps.Bidirectional

/-!
Independent cuts and normal factors for conformal systems.

* Finite cuts preserve small-event estimates and sublinear
  conditional information under arbitrary measurable observations.

* Every nonzero shift is ergodic. On countable alphabets the cut
  laws are equivalent, and positive-probability words remain
  possible after conditioning on all exterior coordinates.
* The continuation estimate leads to simultaneous adaptive hits for
  exponentially many tests under the original process.
* The plane and line actions have polynomially many normal
  products, with rate transfer for arbitrary mass refinements.
* The explicit four-dimensional example has a one-dimensional
  intrinsic axis and three normal coordinates. Its entropy and
  pressure gaps are proved for the actual maps and their compact
  invariant set.
-/
