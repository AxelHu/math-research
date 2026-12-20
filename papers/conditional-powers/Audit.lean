import ConditionalPowers
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/conditional-powers/Audit.lean
CollectAxioms traverses types and proof terms, including imported dependencies.
The separate leanchecker --fresh command replays declarations in a clean kernel.
-/

open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut m := 0
  let mut k := 0
  let mut ts := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`ConditionalPowers).isPrefixOf mod then
      let mut n := 0
      let mut t := 0
      for name in data.constNames do
        let some ci := env.checked.get.find? name | throwError "missing {name}"
        if ci.isUnsafe then throwError "unsafe {name}"
        match ci with
        | .axiomInfo _ => throwError "axiom {name}"
        | .thmInfo _ => t := t+1
        | _ => pure ()
        let (_, st) := ((CollectAxioms.collect name).run env).run audit
        audit := st
        n := n+1
      logInfo m!"module: {mod} constants: {n} proof constants: {t}"
      m := m+1
      k := k+n
      ts := ts+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 861 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants; {audit.axioms}"

#print axioms ConditionalPowers.three_charges
#print axioms ConditionalPowers.path_information
#print axioms ConditionalPowers.filtered_paths
#print axioms ConditionalPowers.counting_margin
#print axioms ConditionalPowers.spread_second
#print axioms ConditionalPowers.pair_variance
#print axioms ConditionalPowers.square_characteristic
#print axioms ConditionalPowers.gaussian_characteristic
#print axioms ConditionalPowers.many_starts
#print axioms ConditionalPowers.good_offset
#print axioms ConditionalPowers.offset_cost
#print axioms ConditionalPowers.tilt_step
#print axioms ConditionalPowers.tilt_iterate
#print axioms ConditionalPowers.retained_mass
#print axioms ConditionalPowers.target_update
#print axioms ConditionalPowers.kernel_add
#print axioms ConditionalPowers.kernel_l1
#print axioms ConditionalPowers.kernel_l2
#print axioms ConditionalPowers.extract_tubes
#print axioms ConditionalPowers.window_exponent
#print axioms ConditionalPowers.enough_windows
#print axioms ConditionalPowers.grassmann_count
#print axioms ConditionalPowers.rounded_loss
#print axioms ConditionalPowers.codimension_loss
#print axioms ConditionalPowers.strict_star
#print axioms ConditionalPowers.full_star
#print axioms ConditionalPowers.sharp_codimension
#print axioms ConditionalPowers.chart_kernel
#print axioms ConditionalPowers.chart_rank
#print axioms ConditionalPowers.all_rows
#print axioms ConditionalPowers.moving_test
#print axioms ConditionalPowers.euler_two
#print axioms ConditionalPowers.patch_nonconstant

#print axioms ConditionalPowers.Coarea.hausdorff_fibre_null
#print axioms ConditionalPowers.Coarea.dimH_fibre_locally
#print axioms ConditionalPowers.GraphUpper.graph_essSup
#print axioms ConditionalPowers.FibreMeasure.mass_lower
#print axioms ConditionalPowers.FibreMeasure.essSup_eq_of_approximants
#print axioms ConditionalPowers.BoxProducts.dimH_power_countable
#print axioms ConditionalPowers.BoxProducts.graph_upper_on_countable_box_products
#print axioms ConditionalPowers.Translation.translation_power
#print axioms ConditionalPowers.BandLp.actual_sum_some_lp
#print axioms ConditionalPowers.BandLimit.regular_density_of_bands

#print axioms ConditionalPowers.ConditionalTail.ae_eventually_cylinder_density
#print axioms ConditionalPowers.ConditionalTail.geometric_weighted_tail
#print axioms ConditionalPowers.SlopeTransfer.lower_slope_of_ball_bound

#print axioms ConditionalPowers.RestrictionSlope.ae_lower_slope_of_countable_restrictions
#print axioms ConditionalPowers.CoveredSlope.ae_upper_slope_from_dyadic_covers
#print axioms ConditionalPowers.ExactConditional.exact_local_from_covers_and_restrictions
#print axioms ConditionalPowers.BoxFibreCounts.ae_fibre_cover_budget
#print axioms ConditionalPowers.BoxFibreCounts.ae_fibre_upper_local_slope

#print axioms ConditionalPowers.MassPacking.cover_of_mass
#print axioms ConditionalPowers.MassPacking.source_covers_of_exact
#print axioms ConditionalPowers.UpperConditional.upper_conditional_of_exact_source

#print axioms ConditionalPowers.ConditionalMixtures.ae_exact_on_part
#print axioms ConditionalPowers.ConditionalMixtures.exactLocal_weighted_sum
#print axioms ConditionalPowers.ConditionalKernel.map_restrict_eq_withDensity_condDistrib
#print axioms ConditionalPowers.ConditionalKernel.condDistrib_density_formula
#print axioms ConditionalPowers.ConditionalKernel.ae_condDistrib_of_address
#print axioms ConditionalPowers.ConditionalKernel.ae_condDistrib_fibre
#print axioms ConditionalPowers.ConditionalKernel.ae_condDistrib_eventually_good
#print axioms ConditionalPowers.CylinderBall.mass_bound_of_cells
#print axioms ConditionalPowers.CylinderDisintegration.goodAddresses_measurable
#print axioms ConditionalPowers.CylinderDisintegration.ae_good_fibre_ball_bounds
#print axioms ConditionalPowers.ConditionalMixtures.part_comparison
#print axioms ConditionalPowers.SubmeasureSlope.discrete_ball_bound
#print axioms ConditionalPowers.SubmeasureSlope.ae_lower_from_comparison_and_discrete_bound
#print axioms ConditionalPowers.SubmeasureSlope.ae_map_of_restriction_exhaustion
#print axioms ConditionalPowers.ActualSlopes.ae_lower_from_good_address_inequality
#print axioms ConditionalPowers.ActualSlopes.ae_upper_actual
#print axioms ConditionalPowers.ActualSlopes.ae_exact_actual
#print axioms ConditionalPowers.ActualGenerative.ae_discrete_ball_data_from_L1_tail
#print axioms ConditionalPowers.ActualGenerative.ae_exact_from_weighted_tails
#print axioms ConditionalPowers.WeightedBandTail.lintegral_tail_of_smoothing
#print axioms ConditionalPowers.WeightedBandTail.weighted_smoothing_errors_ne_top
#print axioms ConditionalPowers.WeightedRefinement.weighted_lintegral_le_of_refinement
#print axioms ConditionalPowers.LocalCriterion.lintegral_stop_bound
#print axioms ConditionalPowers.LocalCriterion.ae_geometric_of_integral
#print axioms ConditionalPowers.LocalCriterion.ae_geometric_stop
#print axioms ConditionalPowers.LocalCriterion.ae_geometric_stop_of_finite_window_sums
#print axioms ConditionalPowers.TaylorSmoothing.integrated_smoothed_perturbation
#print axioms ConditionalPowers.TaylorSmoothing.smoothed_perturbation_le
#print axioms ConditionalPowers.TaylorSmoothing.quadratic_linearization
#print axioms ConditionalPowers.TaylorSmoothing.cylinder_taylor_smoothing
#print axioms ConditionalPowers.QuadraticKernel.quadratic_integral
#print axioms ConditionalPowers.QuadraticKernel.quadratic_integral_le_pair_energy
#print axioms ConditionalPowers.MeasureOperator.kernel_l2_measure
#print axioms ConditionalPowers.MeasureOperator.integral_pow_le_integral_pow_subprob
#print axioms ConditionalPowers.MeasureOperator.kernel_l2_of_power_bound
#print axioms ConditionalPowers.PowerExpansion.character_power
#print axioms ConditionalPowers.PowerExpansion.norm_powerAmplitude_le
#print axioms ConditionalPowers.PowerExpansion.merged_power_amplitude_bound
#print axioms ConditionalPowers.FourierPowerEnergy.character_power_energy

#print axioms ConditionalPowers.DyadicEnergy.lintegral_kernel_shell
#print axioms ConditionalPowers.DyadicEnergy.atomic_pair_energy
#print axioms ConditionalPowers.BallCover.finite_ball_cover
#print axioms ConditionalPowers.BallCover.measure_closedBall_enlarge
#print axioms ConditionalPowers.GaussianMajorant.fourier_weight_eq_kernel
#print axioms ConditionalPowers.GaussianMajorant.kernel_dyadic
#print axioms ConditionalPowers.GaussianPairs.integral_wave_pair
#print axioms ConditionalPowers.GaussianPairs.integrable_pair
#print axioms ConditionalPowers.GaussianPower.gaussian_ball_power_energy
#print axioms ConditionalPowers.GaussianAtomic.gaussian_atomic_energy
#print axioms ConditionalPowers.GaussianCap.ball_energy_small_ball_cap

#print axioms ConditionalPowers.FourierSampling.exists_cutoff_kernel
#print axioms ConditionalPowers.FourierSampling.integral_reproduce_amplitude
#print axioms ConditionalPowers.WeightedSampling.square_integral_le
#print axioms ConditionalPowers.WeightedSampling.reproduce_square_lintegral
#print axioms ConditionalPowers.SamplingTransfer.lintegral_transfer
#print axioms ConditionalPowers.ActualSampling.target_energy_transfer
#print axioms ConditionalPowers.SchwartzEnvelope.targetKernel_unit_cap
#print axioms ConditionalPowers.SchwartzEnvelope.targetKernel_exterior
#print axioms ConditionalPowers.RapidTail.tailBase_finite
#print axioms ConditionalPowers.RapidTail.polynomial_tail
#print axioms ConditionalPowers.TargetBand.target_integral_with_rapid_tail

#print axioms ConditionalPowers.BothCaps.target_power_from_both_caps
#print axioms ConditionalPowers.ScaleConstants.gaussian_strength_scale
#print axioms ConditionalPowers.ScaleConstants.gaussian_cutoff_scale
#print axioms ConditionalPowers.ScaleConstants.gaussian_decay_scale
#print axioms ConditionalPowers.ScaleConstants.source_rate_power
#print axioms ConditionalPowers.ScaleConstants.combined_rate_power
#print axioms ConditionalPowers.ScaleConstants.exterior_power_rescaling

#print axioms ConditionalPowers.SchwartzEnvelope.targetKernel_of_envelope
#print axioms ConditionalPowers.TargetBand.target_integral_of_envelope
#print axioms ConditionalPowers.TargetBand.target_rapid_tail_of_envelope
#print axioms ConditionalPowers.BothCaps.target_power_fixed_envelope
#print axioms ConditionalPowers.UniformScale.scaled_sourceBudget
#print axioms ConditionalPowers.UniformScale.joint_budgets_scale
#print axioms ConditionalPowers.UniformScale.transverse_uniform_band
#print axioms ConditionalPowers.UniformScale.exists_source_shell_ratio

#print axioms ConditionalPowers.OperatorDecay.bound_homogeneous
#print axioms ConditionalPowers.OperatorDecay.operator_from_moment
#print axioms ConditionalPowers.OperatorDecay.operator_from_decay
#print axioms ConditionalPowers.TransverseMoment.rescale_ball
#print axioms ConditionalPowers.TransverseMoment.rescale_support
#print axioms ConditionalPowers.TransverseMoment.enlarge_physical_cap
#print axioms ConditionalPowers.TransverseMoment.support_power_position
#print axioms ConditionalPowers.TransverseMoment.transverse_high_moment
#print axioms ConditionalPowers.TransverseOperator.transverse_fourier_operator

#print axioms ConditionalPowers.BandModes.integrated_mode
#print axioms ConditionalPowers.BandModes.eLpNorm_two_sq
#print axioms ConditionalPowers.BandModes.sum_mode_norm
#print axioms ConditionalPowers.BandModes.sum_mode_squared
#print axioms ConditionalPowers.BandModes.integrated_series

#print axioms ConditionalPowers.GaussianLaw.weightedVolume_finite
#print axioms ConditionalPowers.GaussianLaw.pair_transform_identity
#print axioms ConditionalPowers.GaussianLaw.gaussian_weighted_law
#print axioms ConditionalPowers.GaussianLaw.law_kernel_lintegral_cap
#print axioms ConditionalPowers.GaussianLaw.frequency_ball_law_cap
#print axioms ConditionalPowers.StableCap.map_unit_scale_stable
#print axioms ConditionalPowers.StableCap.bounded_linear_perturbation
#print axioms ConditionalPowers.ObservedGaussian.observed_gaussian_law
#print axioms ConditionalPowers.ObservedGaussian.observed_frequency_ball_cap
#print axioms ConditionalPowers.ObservedGaussian.stable_weighted_frequency_energy

#print axioms ConditionalPowers.LocalizedTail.smoothed_exterior
#print axioms ConditionalPowers.LocalizedTail.dilated_exterior
#print axioms ConditionalPowers.LocalizedTail.smoothed_schwartz_tail
#print axioms ConditionalPowers.PhaseDerivatives.iterated_phase_deriv
#print axioms ConditionalPowers.ParametricWave.line_observation_derivatives
#print axioms ConditionalPowers.ParametricWave.bounded_scaled_drift
#print axioms ConditionalPowers.CoefficientIBP.fourier_coefficient_bound
#print axioms ConditionalPowers.CoefficientIBP.coefficient_l2
#print axioms ConditionalPowers.BandGain.exact_modal_rate
#print axioms ConditionalPowers.BandGain.integrated_series_scale
#print axioms ConditionalPowers.TorusSeries.enumerated_torus_series
#print axioms ConditionalPowers.TorusSeries.cutoff_box_coefficient

#print axioms ConditionalPowers.LocalizedTail.smoothed_schwartz_tail_uniform
#print axioms ConditionalPowers.BandConvolution.inverse_product
#print axioms ConditionalPowers.BandConvolution.convolution_schwartz
#print axioms ConditionalPowers.BandConvolution.band_plancherel
#print axioms ConditionalPowers.BandConvolution.band_plancherel_lintegral
#print axioms ConditionalPowers.SpatialBand.cs_integral
#print axioms ConditionalPowers.SpatialBand.dilation_energy
#print axioms ConditionalPowers.SpatialBand.closedBall_volume_scaled
#print axioms ConditionalPowers.SpatialBand.spatial_cell
#print axioms ConditionalPowers.ScaledBand.inverse_rescale
#print axioms ConditionalPowers.ScaledBand.local_band_reduction
#print axioms ConditionalPowers.DerivativeEnergy.expanded_transform
#print axioms ConditionalPowers.DerivativeEnergy.coordinate_energy
#print axioms ConditionalPowers.ActualDerivativeBand.actual_directional_energy
#print axioms ConditionalPowers.ActualDerivativeBand.uniform_directional_energy

#print axioms ConditionalPowers.DirectionalIBP.repeated_at_line
#print axioms ConditionalPowers.DirectionalIBP.repeated_fourier
#print axioms ConditionalPowers.DirectionalIBP.directional_coefficient_bound
#print axioms ConditionalPowers.DirectionalCoefficientEnergy.coefficient_energy_directional
#print axioms ConditionalPowers.CutAmplitude.weighted_phase_smooth
#print axioms ConditionalPowers.CutAmplitude.affine_amplitude_smooth
#print axioms ConditionalPowers.CutDirectional.cut_derivative_formula
#print axioms ConditionalPowers.CutDirectional.observed_deriv_measurable
#print axioms ConditionalPowers.CutBandEnergy.cut_deriv_joint_measurable
#print axioms ConditionalPowers.CutBandEnergy.cut_deriv_frequency_energy
#print axioms ConditionalPowers.ActualCoefficientDecay.actual_coefficient_decay
#print axioms ConditionalPowers.LatticeModes.summable_lattice_budget
#print axioms ConditionalPowers.LatticeModes.schwartz_lattice_coefficients
#print axioms ConditionalPowers.LatticePeriodization.periodize_continuous
#print axioms ConditionalPowers.LatticePeriodization.periodize_periodic
#print axioms ConditionalPowers.LatticePeriodization.periodizedContinuous_apply
#print axioms ConditionalPowers.LatticeFourier.periodized_coefficient

#print axioms ConditionalPowers.TorusChart.chart_eq_iff
#print axioms ConditionalPowers.TorusChart.exists_periodizedTorus
#print axioms ConditionalPowers.TorusCharacter.mFourier_chart
#print axioms ConditionalPowers.TorusCell.ioc_fundamental
#print axioms ConditionalPowers.TorusCell.coord_measurePreserving
#print axioms ConditionalPowers.TorusCell.cell_no_overlap
#print axioms ConditionalPowers.ActualTorusSeries.chart_coefficient
#print axioms ConditionalPowers.ActualTorusSeries.actual_torus_reconstruction
#print axioms ConditionalPowers.ActualTorusSeries.supported_torus_series
#print axioms ConditionalPowers.ActualTorusSeries.actual_affine_parameter_series
#print axioms ConditionalPowers.StoppedCellPhase.scaled_cell_phase
#print axioms ConditionalPowers.StoppedCellPhase.actual_cell_transform
#print axioms ConditionalPowers.StoppedCellPhase.window_phase_split
#print axioms ConditionalPowers.StoppedCellPhase.bounded_window_drift
#print axioms ConditionalPowers.StoppedCellPhase.actual_windowed_transform
#print axioms ConditionalPowers.IntegrateParameterModes.integrate_modes
#print axioms ConditionalPowers.ParameterAverage.average_cell

#print axioms ConditionalPowers.ClockFreshTail.actual_stops_joint_fresh_law
#print axioms ConditionalPowers.ClockEndpointComposition.endpoint_composes
#print axioms ConditionalPowers.ClockConcreteSemigroup.actualLaw_semigroup_integral
#print axioms ConditionalPowers.ClockDensityNormalization.jointDensity_measure_finite_positive
#print axioms ConditionalPowers.ClockParamMeasurable.bounded_clock_observation_joint_measurable
#print axioms ConditionalPowers.ClockLimitWithoutMean.limit_from_mixed_averages
#print axioms ConditionalPowers.ClockHaarMass.clockSubgroup_density_finite_positive
#print axioms ConditionalPowers.ClockHaarStationary.normalized_word_transports_stationary
#print axioms ConditionalPowers.ClockCanonicalHaar.normalized_clockHaar_probability
#print axioms ConditionalPowers.ClockAverageFubini.clockMean_fubini
#print axioms ConditionalPowers.ClockActualWordProbability.read_reversed_fibre_mass
#print axioms ConditionalPowers.ClockActualTransport.actualLaw_bounded_word_sum
#print axioms ConditionalPowers.ClockActualInvariant.equilibriumLaw_actual_stationary
#print axioms ConditionalPowers.ClockInvariantKernel.equilibrium_actual_bind
#print axioms ConditionalPowers.ClockCesaroStationarity.clockMean_state_harmonicity_bound
#print axioms ConditionalPowers.ClockCesaroStationarity.clockMean_retains_equilibrium_mean
#print axioms ConditionalPowers.ClockUniformLimit.clockMean_uniform_haar

#print axioms ConditionalPowers.OriginalParameterWindows.decompose

#print axioms ConditionalPowers.BandLimit.canonical_density_of_bands
#print axioms ConditionalPowers.PhysicalBandDensity.data_of_gain
#print axioms ConditionalPowers.WholeCylinderDensity.piecewise
#print axioms ConditionalPowers.WholeCylinderDensity.whole
#print axioms ConditionalPowers.StoppedDensityTails.raw_tails
#print axioms ConditionalPowers.NormalizeDensity.law
#print axioms ConditionalPowers.StoppedCutoffs.data
#print axioms ConditionalPowers.PrefactorBallBounds.from_tail

#print axioms ConditionalPowers.BernoulliPrepend.stopped_law
#print axioms ConditionalPowers.PhysicalSimilarityCriterion.actual_word
#print axioms ConditionalPowers.PhysicalSimilarityCriterion.from_test
#print axioms ConditionalPowers.ComplexTransferBand.lower
#print axioms ConditionalPowers.OriginalCylinderTransfer.transfer
#print axioms ConditionalPowers.OriginalTransferStatement.lemma_five_one
#print axioms ConditionalPowers.OriginalTransferFull.lemma_five_one
#print axioms ConditionalPowers.OriginalTransferFull.empty_prefix

#print axioms ConditionalPowers.StrictNeighborhood.ordered
#print axioms ConditionalPowers.ConditionalCellEstimate.conditional_stopped_cell_band_over_prefixes
#print axioms ConditionalPowers.OriginalCellDecay.original_cell_power
#print axioms ConditionalPowers.StoppedCellWeights.cells
#print axioms ConditionalPowers.StoppedDoubleDeletion.split
#print axioms ConditionalPowers.StoppedDoubleDeletion.remainder_mass
#print axioms ConditionalPowers.StoppedFloorCells.cell_radius
#print axioms ConditionalPowers.StoppedTailClipping.mixture_law
#print axioms ConditionalPowers.StoppedAffineProduct.mixture_law
#print axioms ConditionalPowers.OriginalStoppedAverage.average_product
#print axioms ConditionalPowers.OriginalMixtureDecay.original_mixture_power

#print axioms ConditionalPowers.OriginalPhysicalBand.physical
#print axioms ConditionalPowers.OriginalPhysicalEstimate.physical_power
#print axioms ConditionalPowers.CompactPhysicalBand.compact_power
#print axioms ConditionalPowers.MovingStrictDirections.windows
#print axioms ConditionalPowers.FixedKernelFrame.nearby
#print axioms ConditionalPowers.CompactKernelFrame.compact_chart
#print axioms ConditionalPowers.ParameterChartCutoff.cutoff

#print axioms ConditionalPowers.CompactSourceCap.from_uniform_entropy
#print axioms ConditionalPowers.OriginalCommonTail.common_tail
#print axioms ConditionalPowers.OriginalGridCap.geometric
#print axioms ConditionalPowers.FreshTransitionRow.row
#print axioms ConditionalPowers.ActualBlockEntropy.actual
#print axioms ConditionalPowers.TrueBallWindows.actual

#print axioms ConditionalPowers.OriginalSimultaneousCaps.after_every_past
#print axioms ConditionalPowers.StrictTailPhysicalBand.from_prefix
#print axioms ConditionalPowers.OriginalFramedTail.tail
#print axioms ConditionalPowers.InvertibleFrames.closure_in_group
#print axioms ConditionalPowers.DimensionSourceCap.from_dimension
#print axioms ConditionalPowers.AllRadiusChildren.simultaneous
#print axioms ConditionalPowers.CylinderBallRounding.balls
#print axioms ConditionalPowers.ActualPastLaw.conditional
#print axioms ConditionalPowers.OrthogonalChartBalls.same_radius
#print axioms ConditionalPowers.OrthogonalChartBalls.atomic_power

#print axioms ConditionalPowers.OriginalFewHistories.few
#print axioms ConditionalPowers.OriginalPairedRows.rows
#print axioms ConditionalPowers.OriginalOrdinaryTest.ordinary
#print axioms ConditionalPowers.RelativeChildRead.factors
#print axioms ConditionalPowers.ChosenDeficientWitness.choose
#print axioms ConditionalPowers.FewTerminalSlabs.few
#print axioms ConditionalPowers.PhysicalJointRows.compact
#print axioms ConditionalPowers.TrueStopHorizon.whole
#print axioms ConditionalPowers.OriginalCellAverage.own_cell
#print axioms ConditionalPowers.FewHistoryPower.physical

#print axioms ConditionalPowers.OriginalWeightedPotential.step
#print axioms ConditionalPowers.OriginalGaussianTransition.transition
#print axioms ConditionalPowers.OriginalIncrementLaw.law
#print axioms ConditionalPowers.OriginalPotentialRow.row_step
#print axioms ConditionalPowers.ProductNodeMass.tuple_weights
#print axioms ConditionalPowers.ProductNodeMass.original_child_means
#print axioms ConditionalPowers.OriginalConditionalBlock.variance
#print axioms ConditionalPowers.UniformCopyStep.step
#print axioms ConditionalPowers.BlockSmoothingChoice.choose
#print axioms ConditionalPowers.TerminalWordDiameter.radius

#print axioms ConditionalPowers.OriginalFullPower.flatten
#print axioms ConditionalPowers.OriginalRetainedEvent.small_ball
#print axioms ConditionalPowers.OriginalCellAssembly.assemble
#print axioms ConditionalPowers.OriginalActiveBall.event
#print axioms ConditionalPowers.OriginalActiveWeights.conditional
#print axioms ConditionalPowers.OriginalLastEndpoint.bound
#print axioms ConditionalPowers.ActualOffsetUnion.bound
#print axioms ConditionalPowers.ActualOffsetRate.cost
#print axioms ConditionalPowers.StrictCountingParameters.choose

#print axioms ConditionalPowers.OriginalRawPhysicalBand.raw
#print axioms ConditionalPowers.OriginalPhysicalGain.gain
#print axioms ConditionalPowers.RawTransverseChart.exists_chart
#print axioms ConditionalPowers.RawTransverseChart.tube
#print axioms ConditionalPowers.OriginalStrictWindow.window
#print axioms ConditionalPowers.RawBoundedMatrixChart.chart
#print axioms ConditionalPowers.RawBoundedMatrixChart.transported
#print axioms ConditionalPowers.RawBoundedMatrixChart.tools_for_chart

#print axioms ConditionalPowers.OriginalRankGate.joint_onto
#print axioms ConditionalPowers.OriginalAttainedStrictness.strict
#print axioms ConditionalPowers.OriginalPlaneRank.transverse
#print axioms ConditionalPowers.OriginalGrassmannChart.rank_tail
#print axioms ConditionalPowers.OriginalMovingProjection.eq_projection
#print axioms ConditionalPowers.OriginalMovingProjection.continuousAt_formula
#print axioms ConditionalPowers.OriginalGrassmannOperator.rank
#print axioms ConditionalPowers.OriginalGrassmannOperator.actual
#print axioms ConditionalPowers.OriginalFixedRankLift.compact
#print axioms ConditionalPowers.OriginalAffineWindowTube.tube_cap
#print axioms ConditionalPowers.OriginalMatrixWindows.decompose
#print axioms ConditionalPowers.OriginalGrassmannWindows.decompose
#print axioms ConditionalPowers.OriginalRawWindow.push
#print axioms ConditionalPowers.OriginalPlaneWindowInput.decompose
#print axioms ConditionalPowers.OriginalRationalWindows.choose

#print axioms ConditionalPowers.OriginalAffineBandScale.scale
#print axioms ConditionalPowers.OriginalTransferFrequency.choose
#print axioms ConditionalPowers.OriginalTaylorBand.delta_le
#print axioms ConditionalPowers.OriginalTaylorCylinder.choose
#print axioms ConditionalPowers.OriginalStoppedTaylor.choose
#print axioms ConditionalPowers.OriginalStopScale.identity
#print axioms ConditionalPowers.OriginalStopScale.budget
#print axioms ConditionalPowers.OriginalStoppedCylinder.actual
#print axioms ConditionalPowers.OriginalStoppedCylinder.witnessed
#print axioms ConditionalPowers.OriginalWitnessTaylor.choose
#print axioms ConditionalPowers.OriginalPlaneWindowMean.pull
#print axioms ConditionalPowers.OriginalPlanePhysicalWindows.windows
#print axioms ConditionalPowers.OriginalWindowAverage.mean
#print axioms ConditionalPowers.OriginalWindowAverage.source_average
#print axioms ConditionalPowers.OriginalWindowCriterion.ae_stop
#print axioms ConditionalPowers.OriginalWindowAnchor.anchor
#print axioms ConditionalPowers.OriginalWordCost.kernel
#print axioms ConditionalPowers.OriginalWordCost.words

#print axioms ConditionalPowers.OriginalWordWindow.choose
#print axioms ConditionalPowers.OriginalOuterScales.select
#print axioms ConditionalPowers.OriginalLocalTest.local_test
#print axioms ConditionalPowers.OriginalAnalyticRank.maximal
#print axioms ConditionalPowers.OriginalAnalyticRankTests.simultaneous
#print axioms ConditionalPowers.OriginalPlaneLocalTest.test

#print axioms ConditionalPowers.OriginalStarScalar.tube_ae
#print axioms ConditionalPowers.OriginalPinRescaling.tube
#print axioms ConditionalPowers.OriginalStarMotion.nonzero
#print axioms ConditionalPowers.OriginalStarMotion.uniform
#print axioms ConditionalPowers.OriginalStarRows.motion
#print axioms ConditionalPowers.OriginalStarParamTube.tube
#print axioms ConditionalPowers.OriginalAnalyticStarRows.dot_span
#print axioms ConditionalPowers.OriginalAnalyticStarRows.norm_span
#print axioms ConditionalPowers.OriginalStarUniformTube.cap

#print axioms ConditionalPowers.OriginalDeterminantalDimension.bound
#print axioms ConditionalPowers.OriginalAffineRankDimension.bound
#print axioms ConditionalPowers.OriginalOperatorRankDimension.bound
#print axioms ConditionalPowers.OriginalQuotientRank.reduce
#print axioms ConditionalPowers.OriginalSchubertChart.bound
#print axioms ConditionalPowers.OriginalSchubertExceptions.bound

#print axioms ConditionalPowers.OriginalNeighborhoodWindows.windows
#print axioms ConditionalPowers.OriginalStrictCoreTest.test
#print axioms ConditionalPowers.OriginalFrameStrict.framed
#print axioms ConditionalPowers.OriginalProjectionRectangle.localize
#print axioms ConditionalPowers.OriginalFrostmanRestriction.on_patch
#print axioms ConditionalPowers.OriginalPhysicalBorelTest.test
#print axioms ConditionalPowers.OriginalPointTransfer.localized

#print axioms ConditionalPowers.OriginalStoppedOrbitStrict.orbit
#print axioms ConditionalPowers.OriginalStrictPairTest.at_pair
#print axioms ConditionalPowers.OriginalSchubertPairs.pairs
#print axioms ConditionalPowers.OriginalFailureSet.remainder
#print axioms ConditionalPowers.OriginalChartExceptionalTest.tests
#print axioms ConditionalPowers.OriginalChartProjectionLaw.measure

#print axioms ConditionalPowers.OriginalFinitePivots.cover
#print axioms ConditionalPowers.OriginalPlaneAtlas.cover
#print axioms ConditionalPowers.OriginalGlobalSchubert.bound
#print axioms ConditionalPowers.OriginalGlobalProjection.assemble
#print axioms ConditionalPowers.OriginalConditionalCoordinate.transport
#print axioms ConditionalPowers.OriginalRegularCoordinate.linear
#print axioms ConditionalPowers.OriginalProjectedPieces.pass
#print axioms ConditionalPowers.OriginalGrassmannMeasure.measure

#print axioms ConditionalPowers.OriginalPinProductNull.finite
#print axioms ConditionalPowers.OriginalPinRankAE.rank
#print axioms ConditionalPowers.OriginalPinMotionWitness.witness
#print axioms ConditionalPowers.OriginalPinMotionAE.motion
#print axioms ConditionalPowers.OriginalStarPatchMotion.actual
#print axioms ConditionalPowers.OriginalOrderedOutput.density
#print axioms ConditionalPowers.PinSlab.product
#print axioms ConditionalPowers.PinSlab.unrestricted
#print axioms ConditionalPowers.OriginalIndependentStarCap.product

#print axioms ConditionalPowers.LawWindows.common_length
#print axioms ConditionalPowers.GridJump.uniform_input
#print axioms ConditionalPowers.AddressFrames.on_actual_frames
#print axioms ConditionalPowers.GridJump.source_inputs
#print axioms ConditionalPowers.CellPower.atomic_power
#print axioms ConditionalPowers.CellPower.floor_mass
#print axioms ConditionalPowers.CellPower.conditional_law
#print axioms ConditionalPowers.CellPower.of_finite
#print axioms ConditionalPowers.FullCellPower.flatten
#print axioms ConditionalPowers.ProjectionPhysicalBand.raw

#print axioms ConditionalPowers.ProjectionExceptionalSet.image_bound
#print axioms ConditionalPowers.ProjectionExceptionalSet.combined
#print axioms ConditionalPowers.ProjectionLawFromInputs.measure
#print axioms ConditionalPowers.PositivePlaneImages.of_regular_sum
#print axioms ConditionalPowers.PositivePlaneImages.of_plane_law
#print axioms ConditionalPowers.PositivePlaneImages.source_positive
#print axioms ConditionalPowers.PositivePlaneImages.rounded

#print axioms ConditionalPowers.OriginalAffineEmptyTest.empty
#print axioms ConditionalPowers.OriginalEmptyTransfer.glue
#print axioms ConditionalPowers.OriginalAffineGrassmann.law
#print axioms ConditionalPowers.OriginalProjectionFibres.lower
#print axioms ConditionalPowers.OriginalPlaneCoarea.upper
#print axioms ConditionalPowers.OriginalPlaneSetPassage.pass
#print axioms ConditionalPowers.OriginalCountablePlanes.tail
#print axioms ConditionalPowers.OriginalProjectedApproximant.source
#print axioms ConditionalPowers.OriginalHausdorffProjection.set
#print axioms ConditionalPowers.PlaneSlices.of_inner_mass
#print axioms ConditionalPowers.ProjectedSetTransfer.transfer
#print axioms ConditionalPowers.SchubertReadout.bound
#print axioms ConditionalPowers.ProjectedSetInputs.projections
#print axioms ConditionalPowers.ProjectedSetConclusion.set_projections

#print axioms ConditionalPowers.OriginalPinFirstStop.decompose
#print axioms ConditionalPowers.OriginalPinFrameOrbit.family
#print axioms ConditionalPowers.OriginalPinCompactBand.patch
#print axioms ConditionalPowers.OriginalPinCodedBand.windows
#print axioms ConditionalPowers.OriginalPinCellTest.local_test
#print axioms ConditionalPowers.OriginalPinPhysicalNeighborhood.source
#print axioms ConditionalPowers.OriginalPinOpenMotion.outside
#print axioms ConditionalPowers.OriginalStarRectangle.localize
#print axioms ConditionalPowers.OriginalStarPointTest.point
#print axioms ConditionalPowers.OriginalStarParamLaw.law

#print axioms ConditionalPowers.OriginalSingleStarGeneric.generic
#print axioms ConditionalPowers.OriginalGraphBasePosterior.posterior
#print axioms ConditionalPowers.OriginalGraphVerticalPosterior.identify
#print axioms ConditionalPowers.OriginalGraphRationalProfile.lawSet
#print axioms ConditionalPowers.OriginalGraphJointLower.from_profile
#print axioms ConditionalPowers.OriginalGraphInductionStep.append

#print axioms ConditionalPowers.OriginalMixedStarPatch.patch
#print axioms ConditionalPowers.OriginalMixedStarGlobal.global_data
#print axioms ConditionalPowers.OriginalMixedStarLaw.law
#print axioms ConditionalPowers.OriginalPinGrouping.install
#print axioms ConditionalPowers.OriginalPinImageTransfer.image
#print axioms ConditionalPowers.OriginalMixedStarExit.exitLaw
#print axioms ConditionalPowers.OriginalStarNormalize.posterior
#print axioms ConditionalPowers.OriginalPhysicalStarLaw.graph_input
#print axioms ConditionalPowers.OriginalGraphBoxSource.powers
#print axioms ConditionalPowers.OriginalGeometricGraph.star
#print axioms ConditionalPowers.OriginalGeometricGraph.measure
#print axioms ConditionalPowers.OriginalStarEndpoint.null_image
#print axioms ConditionalPowers.OriginalGeometricGraph.sets
#print axioms ConditionalPowers.OriginalAnalyticNormInput.normEdge
#print axioms ConditionalPowers.OriginalLengthStarRule.motion
#print axioms ConditionalPowers.OriginalLengthStarLaw.law
#print axioms ConditionalPowers.OriginalPhysicalLengthStar.pieces

#print axioms ConditionalPowers.OriginalSharpModel.dimension
#print axioms ConditionalPowers.OriginalSharpPlaneObstruction.bad
#print axioms ConditionalPowers.OriginalCantorExample.realize
#print axioms ConditionalPowers.OriginalSharpIntervalLaw.uniform_split
#print axioms ConditionalPowers.OriginalSharpProductSource.noninteger
#print axioms ConditionalPowers.OriginalSharpIndices.noninteger
#print axioms ConditionalPowers.OriginalSharpInteger.from_scalar
#print axioms ConditionalPowers.OriginalSharpGP.concrete
#print axioms ConditionalPowers.OriginalGPDarkLaw.bounds
#print axioms ConditionalPowers.OriginalGPDarkLaw.source
#print axioms ConditionalPowers.OriginalGPRotations.trivial
#print axioms ConditionalPowers.OriginalSharpPaper.line
#print axioms ConditionalPowers.OriginalSharpPaper.projection
#print axioms ConditionalPowers.OriginalSharpPaper.star

#print axioms ConditionalPowers.SharpExceptionEquality.exact_locus
#print axioms ConditionalPowers.SharpExactExamples.noninteger
#print axioms ConditionalPowers.SharpExactExamples.projection
#print axioms ConditionalPowers.SharpStarSingular.endpoint
#print axioms ConditionalPowers.GPAllDirections.line
#print axioms ConditionalPowers.GPSharpness.projection
#print axioms ConditionalPowers.GPSharpness.dim
#print axioms ConditionalPowers.GPSharpness.residual
#print axioms ConditionalPowers.GPSharpness.singular

#print axioms ConditionalPowers.OriginalHeavyFrostman.dimension
#print axioms ConditionalPowers.OriginalFrostmanCompact.common
#print axioms ConditionalPowers.OriginalEuclideanFrostman.compact
#print axioms ConditionalPowers.OriginalFrostmanCapacity.extract
#print axioms ConditionalPowers.OriginalOpenCertificate.capacity
#print axioms ConditionalPowers.OriginalDyadicSubmodular.ssa
#print axioms ConditionalPowers.OriginalDyadicOpen.analytic
#print axioms ConditionalPowers.OriginalPositiveNet.positive
#print axioms ConditionalPowers.OriginalNetAtomic.mesh
#print axioms ConditionalPowers.OriginalBorelFrostman.probability
#print axioms ConditionalPowers.OriginalBorelFrostman.original
#print axioms ConditionalPowers.OriginalGrassmannMeasure.measure_fromSource
#print axioms ConditionalPowers.OriginalAffineGrassmann.law_fromSource
#print axioms ConditionalPowers.OriginalProjectedApproximant.source_withoutFrostman

#print axioms ConditionalPowers.AnalyticFrostman.compact_law
#print axioms ConditionalPowers.AnalyticFrostman.domination
#print axioms ConditionalPowers.AnalyticFrostman.lower_mass
#print axioms ConditionalPowers.AnalyticFrostman.iff_compact
#print axioms ConditionalPowers.AnalyticFrostman.null_iff
#print axioms ConditionalPowers.AnalyticFrostman.null_of_point

#print axioms ConditionalPowers.OriginalAddressSpan.rows
#print axioms ConditionalPowers.OriginalCanonicalCodes.system
#print axioms ConditionalPowers.OriginalRegularCones.compact
#print axioms ConditionalPowers.OriginalPulledCone.cylinder
#print axioms ConditionalPowers.OriginalTangentNull.compact
#print axioms ConditionalPowers.OriginalStoppedTangents.fine
#print axioms ConditionalPowers.OriginalAnalyticStrata.cover
#print axioms ConditionalPowers.OriginalAnalyticNull.ae
#print axioms ConditionalPowers.OriginalSourceNull.ae
#print axioms ConditionalPowers.OriginalNullReadout.grouped
#print axioms ConditionalPowers.OriginalSourceNull.fromSpans
#print axioms ConditionalPowers.OriginalSimilarityLaw.full
#print axioms ConditionalPowers.OriginalGrassmannMeasure.measure_fromProduct
#print axioms ConditionalPowers.OriginalProjectedApproximant.source_fromProduct
#print axioms ConditionalPowers.OriginalGeometricGraph.Source.product

#print axioms ConditionalPowers.ProductProjection.measure_and_approximant
#print axioms ConditionalPowers.ProductProjection.set_of_products
#print axioms ConditionalPowers.GPExceptionalDirections.zero_length
#print axioms ConditionalPowers.GPExceptionalDirections.singular_law
#print axioms ConditionalPowers.GPExceptionalDirections.angular
#print axioms ConditionalPowers.GPLocalSlices.almost_everywhere
#print axioms ConditionalPowers.GPMultiplicity.all_directions
#print axioms ConditionalPowers.GPMultiplicity.singular
#print axioms ConditionalPowers.GPCountWeak.on_sets
#print axioms ConditionalPowers.GPMultiplicity.typical

#print axioms ConditionalPowers.OriginalAddressGroups.addresses
#print axioms ConditionalPowers.OriginalGroupedSources.law
#print axioms ConditionalPowers.OriginalPositiveDomain.normalization
#print axioms ConditionalPowers.OriginalGeometricGraph.Source.same
#print axioms ConditionalPowers.OriginalGraphUnscale.law
#print axioms ConditionalPowers.OriginalGeometricGraph.singleSource
#print axioms ConditionalPowers.OriginalSourceFamilies.Base.combine_law
#print axioms ConditionalPowers.OriginalSourceFamilies.Member.pin_eq
#print axioms ConditionalPowers.OriginalGeometricGraph.Source.family
#print axioms ConditionalPowers.OriginalSourceFamilies.Member.star
#print axioms ConditionalPowers.OriginalFamilyGraphSet.sets
#print axioms ConditionalPowers.OriginalFamilyGraphSet.fromLimit

#print axioms ConditionalPowers.OriginalExceptionalBudget.total
#print axioms ConditionalPowers.OriginalGenericRank.data
#print axioms ConditionalPowers.OriginalGenericRank.range_change
#print axioms ConditionalPowers.OriginalGenericRank.unchanged
#print axioms ConditionalPowers.OriginalSourceCoordinateRank.differential
#print axioms ConditionalPowers.OriginalFamilyPlanes.member
#print axioms ConditionalPowers.OriginalReturnCarrier.actual
#print axioms ConditionalPowers.OriginalReturnDimensions.powers
#print axioms ConditionalPowers.OriginalReturnDimensions.original
#print axioms ConditionalPowers.OriginalFamilyApplications.both
#print axioms ConditionalPowers.OriginalReturnApplications.original
#print axioms ConditionalPowers.OriginalBareSource.Bare.raw
#print axioms ConditionalPowers.OriginalBareApplications.measure
#print axioms ConditionalPowers.OriginalBareApplications.sets
#print axioms ConditionalPowers.OriginalDomainExtension.measurable
#print axioms ConditionalPowers.OriginalDomainExtension.rank
#print axioms ConditionalPowers.OriginalFamilyStarPieces.pieces
#print axioms ConditionalPowers.OriginalAnalyticImages.measure
#print axioms ConditionalPowers.OriginalAnalyticImages.sets

#print axioms ConditionalPowers.OriginalDustWords.good
#print axioms ConditionalPowers.OriginalDustWords.dense
#print axioms ConditionalPowers.OriginalDustAlignment.dense_bad
#print axioms ConditionalPowers.OriginalDustNull.zero
#print axioms ConditionalPowers.OriginalDustNull.opened
#print axioms ConditionalPowers.OriginalDustBaire.residualDense
#print axioms ConditionalPowers.OriginalDustBaire.choose
#print axioms ConditionalPowers.OriginalDustBlocks.individual
#print axioms ConditionalPowers.OriginalDustBlocks.original
#print axioms ConditionalPowers.OriginalDustIFS.system
#print axioms ConditionalPowers.OriginalDustSmallBall.iterate
#print axioms ConditionalPowers.OriginalDustLower.lower
#print axioms ConditionalPowers.OriginalDustSubcritical.cap
#print axioms ConditionalPowers.OriginalDustDimension.residual
#print axioms ConditionalPowers.OriginalDustDimension.exists_scalar
#print axioms ConditionalPowers.OriginalDustSharp.integer
#print axioms ConditionalPowers.OriginalDustSharp.projection
#print axioms ConditionalPowers.OriginalDustSharp.star
#print axioms ConditionalPowers.OriginalDustPlanar.separate
#print axioms ConditionalPowers.OriginalDustPlanar.project
#print axioms ConditionalPowers.OriginalDustPlanarLaw.original
#print axioms ConditionalPowers.OriginalDustPlanarLaw.similarity
#print axioms ConditionalPowers.OriginalDustPresentation.fourCorners
#print axioms ConditionalPowers.OriginalDustEuclidean.sim
#print axioms ConditionalPowers.OriginalDustEuclidean.separated
#print axioms ConditionalPowers.OriginalDustEuclidean.weights
#print axioms ConditionalPowers.OriginalDustEuclidean.linearImage
#print axioms ConditionalPowers.OriginalDustPaper.euclidean

#print axioms ConditionalPowers.OriginalReturnWords.common_clock
#print axioms ConditionalPowers.OriginalReturnWords.completion
#print axioms ConditionalPowers.OriginalReturnWords.Label.connector
#print axioms ConditionalPowers.OriginalReturnClass.narrow
#print axioms ConditionalPowers.OriginalReturnClass.block_inside
#print axioms ConditionalPowers.OriginalReturnClass.auxiliary
#print axioms ConditionalPowers.OriginalReturnClass.alphabet
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.place
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.enlarge
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.Family.distinct
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.compact_law
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.sets
#print axioms ConditionalPowers.OriginalReturnClass.midpoint
#print axioms ConditionalPowers.OriginalReturnClass.generators
#print axioms ConditionalPowers.OriginalReturnClass.rotation_apply
#print axioms ConditionalPowers.OriginalReturnClass.rotation_prod
#print axioms ConditionalPowers.OriginalRotationTopology.compact
#print axioms ConditionalPowers.OriginalReturnClass.dense_loops
#print axioms ConditionalPowers.OriginalReturnClass.neutral_iff
#print axioms ConditionalPowers.OriginalReturnClass.dense_component
#print axioms ConditionalPowers.OriginalReturnClass.finite_rotations
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.restricted
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.approximants
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.restricted_sets
#print axioms ConditionalPowers.OriginalRotationTopology.step_pow_error
#print axioms ConditionalPowers.OriginalRotationTopology.power_hit
#print axioms ConditionalPowers.OriginalRotationTopology.finite_components
#print axioms ConditionalPowers.OriginalReturnClass.finite_parts
#print axioms ConditionalPowers.OriginalReturnClass.sufficient_mono
#print axioms ConditionalPowers.OriginalReturnClass.return_lemma
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.marginal_systems
#print axioms ConditionalPowers.OriginalReturnClass.recover
#print axioms ConditionalPowers.OriginalReturnInformation.chain
#print axioms ConditionalPowers.OriginalReturnInformation.lower
#print axioms ConditionalPowers.OriginalReturnInformation.entropy_ceiling
#print axioms ConditionalPowers.OriginalReturnInformation.upper_slope
#print axioms ConditionalPowers.OriginalReturnInformation.near
#print axioms ConditionalPowers.OriginalReturnInformation.orthogonal_bounds
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.Samples.near
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.simultaneous
#print axioms ConditionalPowers.OriginalReturnInformation.bounded_label_entropy
#print axioms ConditionalPowers.OriginalReturnInformation.finite_net
#print axioms ConditionalPowers.OriginalReturnInformation.dyadic
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.Axes.translate
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.Axes.fibre_count
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.Axes.margin
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.Axes.whole_zero
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.Axes.price_glb
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.Axes.value_lub
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.Axes.entropy_bound
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.Axes.packing
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.Axes.local_box
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.Axes.sets
#print axioms ConditionalPowers.OriginalReturnInformation.mesh_floor
#print axioms ConditionalPowers.OriginalReturnInformation.mesh_limit
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.affine_cover
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.Test.preserve
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.Test.rank_change
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.Axes.price_change
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.Axes.value_change
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.Family.raw_eq
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.Axes.placed_formula
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.Axes.affine_box
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.Axes.dimensions
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.Axes.set_value
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.Axes.affine_value
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.Axes.box_value
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.Axes.affine_limit
#print axioms ConditionalPowers.OriginalReturnInformation.rank_stable
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.Axes.parameters_compact
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.Axes.asTest_onto
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.Axes.rank_lsc
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.Axes.continuous_quotient
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.Axes.test_lsc
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.Axes.minimum
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.Axes.variational
