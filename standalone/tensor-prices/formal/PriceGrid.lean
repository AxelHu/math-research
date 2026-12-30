module

public import PriceGrid.Certificate

/-!
# Finite abelian code grids

The entry point is `PhasePrices.Grid.abelian_grid`. For a subgroup of a
product of arbitrary finite abelian groups and a box side n, it returns
a simultaneous certificate for one fixed instrument. No duality, sweep
solvability, rank formula or geometric price inequality is an input.

## Coverage of the construction

* `rev_separates`, `cyclic_transversal`, `syndrome_coset` and
  `opposite_kernel` prove the digit reversal and annihilator statements.
  The inverse-direction kernel equality is for the actual dual subgroup
  in cyclic primary coordinates. `decompose` supplies those coordinates.
* `router_bijective`, `scan_unique`, `sweep_eq` and `sweep_correct`
  prove local bijectivity and the descending recurrence for every
  syndrome. `boundary_bijective` gives a one-port quotient readout and
  a bijection onto the full digit product on a direction-independent
  support. `unique_interior` proves absence of internal multiplicity.
* `lattice_cut` and `lattice_moment_split` account for the boundary before
  and after pairing opposite directions, with the unsplit code on the
  right. The auxiliary order resolves ties without moving the sites.
* `instrument_isometry`, `transfer_isometry`, `input_unit`,
  `measured_entry` and `outcome_probability` implement the normalized
  operation. The probability formula holds for every unit phase function
  on the full frame. The other conclusions about signed outputs use all
  input coefficients equal to one before normalization.
* `grid_rank` proves the product of the translated input matrix ranks
  at every threshold over any field. `grid_flat` certifies flatness over
  the complex numbers by the identity rank(M) M M* M = mass M.
  The proof pastes opposite sweeps and decomposes the support into
  rectangles without assuming the boundary is a subgroup.
* `directional_identity` integrates the actual log ranks in the threshold.
  `average_grid_eq` and `average_grid_lower` give the averaged equality
  for signed outputs and lower bound for arbitrary coefficients on the
  same support. `averageBoundary_integrable` and `averageCut_integrable`
  establish finiteness for measurable projections with first moments.
* `charge_rate` and `sublinear_charge` give the first-order boundary
  estimate and the negligible per-copy cost of a sublinear coefficient
  times the full exterior log dimension.

## Conventions and scope

The concrete layout uses a full check box of side n+1, keeping cells
with only exterior inputs. There are exactly (n+1)^r - n^r exterior
ports per primary coordinate. For the Walsh operation the chosen padding
is Q = 2^D with D the ambient index of the code. Local unnormalized
entries lie in {0,1,-1}. The real height function used in the recurrence
is auxiliary. For physical cuts the same threshold is used on every
factor of each unsplit site.

These are finite group, matrix, measure and limit theorems. The angular
measure and normalization are left to the caller. The package does not
identify a general tensor price with a cut integral, prove an adelic
comparison or invoke a postulated price identity. It has no dependency
on the other price libraries.
-/
