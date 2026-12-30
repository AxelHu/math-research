module

public import PricePlane.Amplify
public import PricePlane.Sharp
public import PricePlane.Floor
public import PricePlane.Prices
public import PricePlane.Displacement
public import PricePlane.CopyCost
public import PricePlane.Integrated

/-!
# Controlled operations and joint interpolation in the plane

All declarations live under PhasePrices.Plane. The constructions can be
checked independently of the general price library. This entry point
records the scope of the proofs and the interfaces for using them.

## Two-end programming and compressed records

* remove_create, contract_gram and kernel_twice use explicit signed
  matrices over the complex numbers. The full exterior space permits
  exact half-size programs for every nonzero contraction.
* controlled, middle_bound and the three block estimates implement a
  common middle map for a family of unitaries with arbitrary external
  reference indices. program_charge includes the returned EPR price.
* Gate.sharp proves that the squared norm of this specific middle map
  is exactly 2d-1. The upper bound uses the least possible maximal
  support weight in an eigenspace. The lower bound is attained by
  deleting entries of one filled row. Gate.arbitrary reindexes this
  sharper bound, and Gate.amplify removes the additive overhead.
* word_count, compression and typeSize_bounds prove the factorial
  formula and loss at most q log(n+1) without asymptotic enumeration.
  Layout.regroup, station and Layout.compressed give the relabeling,
  the controlled sorting permutation and the normalized output identity.
  The records are the complete uniform product alphabet.
* Layout.net_le estimates the actual expenses using moving endpoints
  and exact collinearity at every station. Layout.asymptotic fixes a
  radius before sending the multiplicity to infinity.
  Layout.average_of_ledger is conditional on the gross finite price
  comparison. The concrete operations and their cost estimates are
  proved separately. The sharper Layout.efficient_asymptotic and
  Layout.efficient_average use coefficient one instead of 3/2.
* Channel.converse and Channel.cost_floor bound transmission dimensions
  and total price for a single common contractive block map with
  contractive control-dependent endpoints. Only the prescribed entries
  of signed shifts are required. The results on few controls, program
  covariance and arbitrary sorting ties in the accompanying notes are
  outside the Lean development.

## Interpolation and arbitrary couplings

* layer_split and routes_sum use both adjacent exterior powers.
  Geometry.reassemble and Geometry.tag_energy hold entrywise on arrays
  with arbitrary auxiliary indices. Geometry.part_ne shows that legal
  branches preserve nonvanishing. Geometry.travel_path computes the
  two path costs on actual segments.
* layer_ratios gives both signed upper bounds exactly for every
  alphabet size at least two, with reverse losses at most log 4.
  Geometry.select includes zero-length segments.
* BoundedGaps.coupling compares arbitrary laws with equal one-site
  marginals. The split tree gives a residual oscillation bound of
  sum(cap) / 2^(s+1) after s complete rounds. At most one addition
  is charged per level of the tree along any path.
* joint_execution constructs the full finite-power certificate with
  actual summands, legal degrees, auxiliary tags and gross prices.
  uniform_execution makes the scale threshold independent of alphabet
  sizes and reference indices. displacement_execution specializes it
  to the correlated two-corner construction.
* Execution.sound interprets these certificates under the local price
  rules OneStep and Rules. Prices.bound and price_uniform require these
  rules on an unbounded sequence of powers, a fixed per-addition cost,
  and the endpoint gap bounds. These are explicit interpretation
  hypotheses. No model of the original axioms of plane prices is built.

## Three-point copying and boundary packing

* Sparse.dense constructs progression-free sets on square powers n=k²
  with log-size deficit at most 4 k log q. Sparse.copy realizes the
  three local filters as coordinate restrictions, with the exact
  normalized output factor. Sparse.asymptotic_copy bounds their cost.
* Grid.rescale, packDigits and Grid.total give finite grid packing,
  the digit bijection, and the integrated loss for any direction law
  with the stated integrability properties. Calculation of a Gaussian
  radial moment, the polygon sweep and the global code argument remain
  outside this development.

## Local check

The modules are compiled in dependency order with Lean 4.37.1,
two threads and warnings as errors. Only the PricePlane sources and
the installed mathlib dependencies are needed. Principal declarations
can be audited with the ordinary Lean print-axioms command.
-/
