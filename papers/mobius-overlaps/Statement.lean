import MobiusOverlaps

/-! Reader for the cut and normal-factor results. The pressure sums use
natural logarithms. Entropy in the concrete four-map system is
measured in bits. -/

/- Exact normal words, certified on the same seed at every length. -/
#check MobiusOverlaps.Normal.denominator
#check MobiusOverlaps.Normal.seed_free
#check MobiusOverlaps.Normal.free

/- The sphere action and its two finite representatives. -/
#check MobiusOverlaps.Example.invert_twice
#check MobiusOverlaps.Example.letter_injective
#check MobiusOverlaps.Example.no_common_fixed
#check MobiusOverlaps.Example.commute
#check MobiusOverlaps.Example.twist_formula
#check MobiusOverlaps.Example.digit_body
#check MobiusOverlaps.Example.body_radius
#check MobiusOverlaps.Example.disjoint_digits
#check MobiusOverlaps.Example.factor_bounds

/- The compact invariant set, its unique characterization and its axis. -/
#check MobiusOverlaps.Example.compact
#check MobiusOverlaps.Example.contains_zero
#check MobiusOverlaps.Example.infinite
#check MobiusOverlaps.Example.invariant
#check MobiusOverlaps.Example.on_axis
#check MobiusOverlaps.Example.compactSet_invariant
#check MobiusOverlaps.Example.compactSet_unique
#check MobiusOverlaps.Example.onAttractor_iff

/- Full functions and restrictions at a fixed depth. -/
#check MobiusOverlaps.Example.full_free
#check MobiusOverlaps.Example.same_restriction
#check MobiusOverlaps.Example.full_count
#check MobiusOverlaps.Example.restricted_count
#check MobiusOverlaps.Example.full_fibre
#check MobiusOverlaps.Example.restricted_fibre
#check MobiusOverlaps.Example.entropy_rates

/- Conformality in Euclidean space and derivative weights. -/
#check MobiusOverlaps.Example.euclidean_distance
#check MobiusOverlaps.Example.contraction
#check MobiusOverlaps.Example.conformal_derivative
#check MobiusOverlaps.Example.derivative_norm
#check MobiusOverlaps.Example.weight_derivative
#check MobiusOverlaps.Example.weight_bounds
#check MobiusOverlaps.Example.same_weight

/- Pressure limits and strictly separated roots. -/
#check MobiusOverlaps.Example.pressure_limit
#check MobiusOverlaps.Example.full_limit
#check MobiusOverlaps.Example.intrinsic_sum_limit
#check MobiusOverlaps.Example.full_sum_limit
#check MobiusOverlaps.Example.pressure_gap
#check MobiusOverlaps.Example.weighted_gap
#check MobiusOverlaps.Example.entropy_quotient_gap

/- Direct upper bounds from geometry. -/
#check MobiusOverlaps.Example.piece_cover
#check MobiusOverlaps.Example.piece_diam
#check MobiusOverlaps.Example.actual_dimension
#check MobiusOverlaps.Example.cell_count
#check MobiusOverlaps.Example.shannon_upper
#check MobiusOverlaps.Example.renyi_upper
#check MobiusOverlaps.Example.true_vs_full

/- One and two normal directions, with an arbitrary restriction index. -/
#check MobiusOverlaps.Small.line
#check MobiusOverlaps.Small.plane
#check MobiusOverlaps.Small.plane_products
#check MobiusOverlaps.Small.line_fibre
#check MobiusOverlaps.Small.plane_fibre
#check MobiusOverlaps.Small.subexp_budget

/- Mass refinement, including ordinary and weighted sums. -/
#check MobiusOverlaps.Small.unique_bucket
#check MobiusOverlaps.Small.ofWords
#check MobiusOverlaps.Small.info_refine
#check MobiusOverlaps.Small.power_refine
#check MobiusOverlaps.Small.Fibres.entropy
#check MobiusOverlaps.Small.Fibres.weighted
#check MobiusOverlaps.Small.entropy_rate_iff
#check MobiusOverlaps.Small.pressure_rate_iff

/- Dyadic comparisons for Borel probability measures. -/
#check MobiusOverlaps.Example.tile_measurable
#check MobiusOverlaps.Example.tile_sum
#check MobiusOverlaps.Example.charged_sum
#check MobiusOverlaps.Example.charged_occupied
#check MobiusOverlaps.Example.fromMeasure
#check MobiusOverlaps.Example.measure_information
#check MobiusOverlaps.Example.measure_renyi
#check MobiusOverlaps.Example.measure_gap
#check MobiusOverlaps.Example.measure_shannon_gap

/- Absolute continuity, independent cuts and auxiliary observations. -/
#check MobiusOverlaps.Cuts.tail_tends_to_zero
#check MobiusOverlaps.Cuts.truncate
#check MobiusOverlaps.Cuts.Controls.event
#check MobiusOverlaps.Cuts.Controls.kernel
#check MobiusOverlaps.Cuts.Controls.independent
#check MobiusOverlaps.Cuts.Uniformly.small
#check MobiusOverlaps.Cuts.Uniformly.tendsto_zero
#check MobiusOverlaps.Cuts.Uniformly.dominated
#check MobiusOverlaps.Cuts.Uniformly.mixture
#check MobiusOverlaps.Cuts.Process.shift_joint
#check MobiusOverlaps.Cuts.Process.one_cut
#check MobiusOverlaps.Cuts.Process.many_cuts
#check MobiusOverlaps.Cuts.Process.observed_cuts
#check MobiusOverlaps.Cuts.Process.transfer_events

/- Information density, arbitrary finite partitions and sublinear transfer. -/
#check MobiusOverlaps.Cuts.Table.log_form
#check MobiusOverlaps.Cuts.Table.cmi_nonneg
#check MobiusOverlaps.Cuts.Table.density_bound
#check MobiusOverlaps.Cuts.Table.heavy_small
#check MobiusOverlaps.Cuts.Readout.comparison
#check MobiusOverlaps.Cuts.Observation.test_le
#check MobiusOverlaps.Cuts.Observation.compare
#check MobiusOverlaps.Cuts.Uniformly.finite_information
#check MobiusOverlaps.Cuts.Uniformly.observation_information
#check MobiusOverlaps.Cuts.Process.cut_information

/- Positive cylinders and uniform conditional continuation probabilities. -/
#check MobiusOverlaps.Cuts.Process.independent_tail
#check MobiusOverlaps.Cuts.Process.cylinder_pos
#check MobiusOverlaps.Cuts.Process.rare_small
#check MobiusOverlaps.Cuts.Process.tail

/- Adaptive trials and simultaneous localization for exponential families. -/
#check MobiusOverlaps.Cuts.Process.few_good
#check MobiusOverlaps.Cuts.Process.cylinder_step
#check MobiusOverlaps.Cuts.Process.unconditioned
#check MobiusOverlaps.Cuts.Process.good_but_missed
#check MobiusOverlaps.Cuts.Process.success_mass
#check MobiusOverlaps.Cuts.Process.many_targets
#check MobiusOverlaps.Cuts.Process.simultaneous_tests

/- Uniform positive recurrence, powers of the shift and blocking. -/
#check MobiusOverlaps.Cuts.Process.lower_recurrence
#check MobiusOverlaps.Cuts.Process.ergodic
#check MobiusOverlaps.Cuts.Process.ergodic_power
#check MobiusOverlaps.Cuts.Process.blocked_joint
#check MobiusOverlaps.Cuts.Process.blocked
#check MobiusOverlaps.Cuts.Process.positive_blocks

/- Equivalence on countable alphabets and two-way transfer. -/
#check MobiusOverlaps.Cuts.Process.adjacent_forward
#check MobiusOverlaps.Cuts.Process.adjacent_backward
#check MobiusOverlaps.Cuts.Process.reverse_cut
#check MobiusOverlaps.Cuts.Process.mutual_cut
#check MobiusOverlaps.Cuts.Process.reference_mutual
#check MobiusOverlaps.Cuts.Process.cut_event_iff
#check MobiusOverlaps.Cuts.Process.cut_information_iff

/- Conditioning on every exterior coordinate at once. -/
#check MobiusOverlaps.Cuts.Process.replacement_equivalent
#check MobiusOverlaps.Cuts.Process.exterior_equivalence
#check MobiusOverlaps.Cuts.Process.density_positive
#check MobiusOverlaps.Cuts.conditional_positive
#check MobiusOverlaps.Cuts.Process.posterior
#check MobiusOverlaps.Cuts.Process.posterior_pos
#check MobiusOverlaps.Cuts.Process.finite_energy
