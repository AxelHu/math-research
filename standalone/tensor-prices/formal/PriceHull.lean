module

public import PriceHull.Canonical
public import PriceHull.Coordinates
public import PriceHull.Simultaneous

/-!
# Eliminating auxiliary sites on a Euclidean flat

All declarations use `PhasePrices.Hull`. This package verifies the new
metric argument and its application to simultaneous comparison. The
price interface indexes tests by a type `U` of nonzero tensors. It is
independent of the coefficient field.

* `coordinates_interior` and `restore_hull` implement the reduction to
  coordinates on the span of differences for arbitrary finite placements.
* `common_derivative` obtains one differentiability point for all extra
  sites by Rademacher in coordinates on the old affine span.
  `rescaled_limit` proves the first-order identity by the CN inequalities
  in opposite directions. `tangent_distances` identifies its Euclidean model.
* `ray_ground`, `ray_pair` and `flat_region` compare the entire convex
  region, including equal-height points. `strict_width` proves strict
  increase of the support integral by separation and full support.
  `apex_mem` and `recover_aux` exclude all auxiliary directions outside
  the old hull using the convex-region diagonal law.
* `pointedTangent` constructs the rescaled metric quotient and its CN
  segments. `zoom_price_limit` proves the convergence and independence
  of representatives for every test, from the movement bound.
* `geometric_domination` supplies a single placement for all tests.
  `geometric_system` passes to the abstract family of extensions.
  `minimal_iff_placement` classifies pointwise minimal extensions.
  `assisted_minimum` gives the exact assisted formula conditional on the
  external price extension identity. `simultaneous_bounds` and
  `common_minimum_iff` give simultaneous variants.

External spectral inputs are explicit. `Geometry` requires a geodesic
realization of one extension with the specified old hull and prices, CN
segments, convexity and transport, and the scale test for binary labels.
`ZoomDiagonal` is the ordinary convex-region diagonal formula on the
rescaled limit, with a measure positive on open sets and of finite first
moment. `FlatSystem` also requires that old hull placements be allowed
extensions. `ExactExtension` identifies the assisted closure supremum
with a minimum over the original class of extensions. The package does
not construct spectral points from tensors or prove these external
results of the Euclidean, arithmetic, and matrix multiplication papers.
-/
