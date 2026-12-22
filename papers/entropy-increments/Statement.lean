import EntropyIncrements

open EntropyIncrements
open EntropyIncrements.Gauss

/-! Public statements with their actual definitions of entropy and support. -/

#print weight
#print countableAtom
#print countableEntropy
#print subsetEntropy
#print iidEntropy
#print shifted
#print RealData.activeWeight

#check fractional_power
#check fractional_power_eq_iff
#check fractional_unshifted
#check finite_fractional_power
#check iid_increment
#check iid_power_step
#check iid_power_strictMono

#print axioms fractional_power
#print axioms fractional_power_eq_iff
#print axioms fractional_unshifted
#print axioms finite_fractional_power
#print axioms iid_increment
#print axioms iid_power_strictMono

/-! Gaussian construction and the countable limit. -/

#check score_projection
#check curve_derivative
#check curve_finish
#check fisher_deriv_formula
#check fisher_deriv_lipschitz
#check chaos_contraction
#check Correlated.score_joint
#check proj_variance_packing
#check block_test
#check productData
#check countable_real_signal
#check cutWeight_discreteEntropy_tendsto
#check tendstoUniformly_countableCurve
#check smooth_channel_limit
#check block_profile_limit
#check limit_data
#check countable_product_data

/-! Scalar interval estimate, comparison, equality, and corollaries. -/

#print EntropyIncrements.Profile
#print EntropyIncrements.RealData
#print EntropyIncrements.Allocation

#check EntropyIncrements.Profile.last_peak
#check EntropyIncrements.Profile.enveloped
#check EntropyIncrements.Envelope.center
#check EntropyIncrements.IntervalCost.Parameters.tangent
#check EntropyIncrements.IntervalCost.propagate
#check EntropyIncrements.IntervalCost.slope_of_contact
#check EntropyIncrements.IntervalCost.peak_exit
#check EntropyIncrements.Profile.interval
#check EntropyIncrements.RealData.part_le
#check EntropyIncrements.RealData.all_shifts
#check EntropyIncrements.RealData.whole_window
#check EntropyIncrements.RealData.simultaneous
#check EntropyIncrements.RealData.estimate
#check EntropyIncrements.RealData.exact_power
#check EntropyIncrements.RealData.strict_power
#check EntropyIncrements.RealData.equality
#check unshifted_gap
#check RealData.mean_gain
#check RealData.deletions
#check packing_equality

#print EntropyIncrements.Gauss.Factors.Factor
#print EntropyIncrements.Gauss.Factors.Factor.Y
#print EntropyIncrements.Gauss.Factors.Factor.H
#print EntropyIncrements.Gauss.Factors.Factor.L
#print EntropyIncrements.Gauss.Factors.Factor.law
#print EntropyIncrements.Gauss.Factors.Factor.conditional
#print EntropyIncrements.Gauss.Factors.Factor.same
#print EntropyIncrements.Gauss.Factors.Law.Same
#print EntropyIncrements.Gauss.Factors.Law.mean
#print EntropyIncrements.Gauss.Factors.Law.variance
#print EntropyIncrements.Gauss.Factors.Criterion
#print EntropyIncrements.Gauss.Factors.Factor.ratios
#print EntropyIncrements.Gauss.Factors.Factor.coeff
#print EntropyIncrements.Gauss.Factors.Factor.maximalCorrelation

#check EntropyIncrements.Gauss.Factors.bell_log_bound
#check EntropyIncrements.Gauss.Factors.posterior_log
#check EntropyIncrements.Gauss.Factors.sample_log
#check EntropyIncrements.Gauss.Factors.Law.test_limit
#check EntropyIncrements.Gauss.Factors.Law.test_cap
#check EntropyIncrements.Gauss.Factors.Factor.gain_eq
#check EntropyIncrements.Gauss.Factors.Factor.gain_bounds
#check EntropyIncrements.Gauss.Factors.Factor.increment_limit
#check EntropyIncrements.Gauss.Factors.Factor.gain_integral
#check EntropyIncrements.Gauss.Factors.Factor.pair_test
#check EntropyIncrements.Gauss.Factors.Criterion.cap_bound
#check EntropyIncrements.Gauss.Factors.Criterion.common_M
#check EntropyIncrements.Gauss.Factors.Criterion.integrated
#check EntropyIncrements.Gauss.Factors.Criterion.realization
#check EntropyIncrements.Gauss.Factors.Criterion.strict
#check EntropyIncrements.Gauss.Factors.Factor.coeff_test
#check EntropyIncrements.Gauss.Factors.Factor.coeff_min
#check EntropyIncrements.Gauss.Factors.convolution_power
#check EntropyIncrements.Gauss.Factors.convolution_power_eq_iff
#check EntropyIncrements.Gauss.Factors.Factor.correlation_lower
#check EntropyIncrements.Gauss.Factors.Factor.correlation_strict
#check EntropyIncrements.Gauss.Factors.Factor.correlation_eq_iff
