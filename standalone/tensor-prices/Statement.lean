module

import PhaseNorms

/-! # A selection of theorem statements

Read the stated assumptions and definitions before applying any result.
Some statements are implications between abstract interfaces. Their use
in a concrete tensor model may involve additional arguments in the text.
For the full declaration and axiom inventory, use Audit.lean. -/

/- Calibration, regularization and projections -/
#check PhasePrices.calibrated
#check PhasePrices.torsion_price
#check PhasePrices.Realizable.dual
#check PhasePrices.Realizable.catalyst
#check PhasePrices.LabelData.slopes
#check PhasePrices.Cost.duality

/- Geometric rules, fixed supports and contraction tests -/
#check PhasePrices.Grid.abelian_grid_rank
#check PhasePrices.Reading.arbitrary_recover
#check PhasePrices.Hull.simultaneous_domination
#check PhasePrices.Split.two_bases_max_gl
#check PhasePrices.Triangle.block_factorization
#check PhasePrices.Pattern.universal
#check PhasePrices.Access.critical_charge

/- Ordered comparisons and the first nonreal moments -/
#check PhasePrices.Frame.full_transfer
#check PhasePrices.Transfer.full_transfer
#check PhasePrices.Chain.phase_power_iff_even
#check PhasePrices.Imaginary.first_observation
#check PhasePrices.Imaginary.moment_low
#check PhasePrices.Imaginary.raw_all_powers
#check PhasePrices.Imaginary.Affine.first_k
#check PhasePrices.Imaginary.Roots.first_k

/- Degree, depth, orders and testing profiles -/
#check PhasePrices.Polar.relative_degree
#check PhasePrices.Spectrum.exact_bound
#check PhasePrices.Polar.witt_relative_degree
#check PhasePrices.Polar.nonlocal_iff_infinite
#check PhasePrices.Polar.joint_finite_iff_primary
#check PhasePrices.Attain.staircase_with_infinity
#check PhasePrices.Depth.height_gain
#check PhasePrices.Depth.depth_floor
#check PhasePrices.Depth.spike_profile
#check PhasePrices.Depth.ceiling_profile
#check PhasePrices.Spike.degree_spike
#check PhasePrices.Spike.spike_many
#check PhasePrices.Low.phase_degree
#check PhasePrices.Attain.simultaneous
#check PhasePrices.Primary.simultaneous

/- Powers, records and actual unitary maps -/
#check PhasePrices.Parity.field_power
#check PhasePrices.Parity.field_cycle
#check PhasePrices.Rectangle.raw_record_iff_bilateral
#check PhasePrices.RecordUnitary.projective_iff_bilateral
#check PhasePrices.RecordSingle.comparison_iff_erasure
#check PhasePrices.RecordSingle.comparison_iff_double
#check PhasePrices.RecordSingle.comparison_repeat
#check PhasePrices.RecordSingle.comparison_protected
#check PhasePrices.RecordSingle.one
#check PhasePrices.RecordSingle.two_bilateral
#check PhasePrices.RecordSingle.many_original
#check PhasePrices.RecordSingle.lu_of_power

#print axioms PhasePrices.Realizable.dual
#print axioms PhasePrices.Imaginary.Affine.first_k
#print axioms PhasePrices.Primary.simultaneous
#print axioms PhasePrices.Parity.field_power
#print axioms PhasePrices.RecordSingle.two_bilateral
#print axioms PhasePrices.RecordSingle.many_original
