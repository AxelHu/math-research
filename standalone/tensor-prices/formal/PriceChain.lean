module
public import PriceChain.Profile
public import PriceChain.Matrix
public import PriceChain.Split
public import PriceChain.Cost

/-!
# Exact component costs for a pair of six-readout phases

All results are in `PhasePrices.Chain`. The main interface uses finite
symbol permutations and local circle-valued functions. In particular,
the auxiliary component phases have no polynomial hypothesis.

* `binary_iff` and `nonsquare_iff` give the exact minimum total
  cardinality over finite nonempty permutations of components.
  `CostBound.weight` bounds the invariant weight per alphabet symbol.
* `one_iff`, `two_iff`, `nonsquare_one`, `nonsquare_two_iff` are
  dimension statements for a fixed component and a two-cycle.
  `Regular.fixed_upper` and `Regular.moving_upper` construct the two
  types of exchange by compression to the image of the successor.
* `relabel_iff` derives the common affine map. `AffineMatch.rows`
  extracts a pair of trace observations on the subspace of stable rows.
  `TraceMatch.lift` recovers a simultaneous congruence over the field.
  The supplementary `AffineMatch.observations` uses joint locality
  of the third differences directly.
* `phase_iff`, `chain_indecomposable`, `no_phase_power` and
  `phase_power_iff_even` address ordinary changes of alphabet,
  arbitrary split phases and powers of the two examples.
* `pencil_witness`, `pencil_fixed`, `pencil_different`,
  `nonsquare_fixed` and `nonsquare_different` permit arbitrary
  singular, nonsymmetric auxiliary pencils. `fixed_shape`,
  `moving_shape`, `odd_shape` recover chain bases at equality.
  `trim_exists` realizes the regular pencil on a subspace of the
  original alphabet. `Trim.transport` and `Trim.fixed_profile`,
  `Trim.moving_profile`, `Trim.odd_profile` give congruence and
  lower bounds on the ranks of all powers of the reduced successor.
  The matrix and operator modules give further entry points,
  including primitive classes in the self-adjoint case.

The passage from local unitaries on arbitrary quantum systems to
permutations of components, the spectral interpretation of weights,
and entropy inequalities are outside this library.
-/
