module

public import PriceAtoms.Expansion

/-!
# Atomic extension of logarithmic prices

All declarations use the namespace `PhasePrices`.

* `exists_atomicGauge` takes a cover by finite certificates and a family
  of separating support functions, with the atom comparison explicit.
* `exists_gauge_of_atomRate` deduces that comparison from an overlap
  estimate on the positive powers.
* `exists_gauge_of_expansion` obtains the cover from finite expansions
  using only scaled local contractions of the unit.
* `Gauge.le_atomicGauge` gives the maximality of this extension.

The output is a submultiplicative gauge on the specified model. The
separate multiplicative regularization is not needed to prove any of
these facts.
-/
