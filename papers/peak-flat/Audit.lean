import PeakFlat
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/peak-flat/Audit.lean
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
    if (`PeakFlat).isPrefixOf mod then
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
  unless m == 297 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants; {audit.axioms}"

#print axioms PeakFlat.neg_bound
#print axioms PeakFlat.barrier
#print axioms PeakFlat.grow
#print axioms PeakFlat.variance
#print axioms PeakFlat.lag
#print axioms PeakFlat.renewal
#print axioms PeakFlat.step
#print axioms PeakFlat.packing
#print axioms PeakFlat.phases
#print axioms PeakFlat.block_mean
#print axioms PeakFlat.loss
#print axioms PeakFlat.compensate
#print axioms PeakFlat.block_growth

#print axioms PeakFlat.Moment.volume_le_moment
#print axioms PeakFlat.Rates.moment_optimized
#print axioms PeakFlat.Rates.spectrum_rate_of_bounds
#print axioms PeakFlat.Rates.nth_deficit_rate_of_bounds

#print axioms PeakFlat.Packing.sum_prior_norm
#print axioms PeakFlat.Packing.position_norm_bound
#print axioms PeakFlat.Packing.separated_lacunary_positions
#print axioms PeakFlat.Packing.spectral_volume_lower
#print axioms PeakFlat.Packing.phase_lipschitz
#print axioms PeakFlat.Packing.compact_charFun_lipschitz
#print axioms PeakFlat.Packing.ratio_pow_le_choose
#print axioms PeakFlat.Packing.compact_characteristic_packing

#print axioms PeakFlat.EntropyBarrier.log_one_add_lower
#print axioms PeakFlat.EntropyBarrier.finite_peak_entropy_bound
#print axioms PeakFlat.EntropyPhase.rounded_complex_peak
#print axioms PeakFlat.RieszOrthogonality.signedFrequency_norm
#print axioms PeakFlat.RieszOrthogonality.riesz_integral_one
#print axioms PeakFlat.EntropyCellCounting.log_barrier_oscillation
#print axioms PeakFlat.EntropyCellCounting.center_sum_from_positive_test
#print axioms PeakFlat.FourierCellEntropy.fourier_grid_entropy_drop

#print axioms PeakFlat.ActualMeshRate.convolution_mesh_shannon_limsup
#print axioms PeakFlat.ActualMeshRate.convolution_shannon_dimension_deficit
#print axioms PeakFlat.FourierStrict.peakHeight_lt_one_of_affine_spanning
#print axioms PeakFlat.FourierCollision.fourier_even_collision
#print axioms PeakFlat.ActualMoment.fourier_even_moment_collision_bound
#print axioms PeakFlat.ActualMoment.fourier_large_spectrum_from_collision
#print axioms PeakFlat.FourierQuadratic.actual_fourier_gaussian_near_origin
#print axioms PeakFlat.ActualArray.arrayLaw_local_gaussian
#print axioms PeakFlat.ActualArray.arrayLaw_exponential_annulus
#print axioms PeakFlat.CenteredTaylor.actual_array_normalized_error
#print axioms PeakFlat.CenteredLaw.centered_phase_mean_zero
#print axioms PeakFlat.CenteredLaw.centered_modulus_same

#print axioms PeakFlat.SignedFourierTransport.band_cutoff_transport
#print axioms PeakFlat.AffineWindowLaw.band_of_genuine_affine_mixture
#print axioms PeakFlat.BoundedCharacteristicDerivatives.fourier_iterated_derivative_le
#print axioms PeakFlat.ProductDerivativeLoss.iterated_deriv_product_loss_on_good
#print axioms PeakFlat.FourierWeightedWindow.weighted_compact_window_bound
#print axioms PeakFlat.FourierWeightedWindow.window_defect_support
#print axioms PeakFlat.ScaledCutoffDerivatives.cutoffDifference_derivatives_uniform
#print axioms PeakFlat.WeightedArrayDefect.actual_array_window_defect
#print axioms PeakFlat.ExponentialWindowRate.eventual_polynomial_absorbed_by_exponential

#print axioms PeakFlat.FirstStoppedMixture.exists_uniform_stopping_depth
#print axioms PeakFlat.ActualStoppedLaw.actual_first_stopped_mixture
#print axioms PeakFlat.ActualStoppedLaw.actual_stopped_scales
#print axioms PeakFlat.ArrayFiniteMixture.band_arrayLaw_of_finite_child_mixtures
#print axioms PeakFlat.StoppedArrayTransport.exact_band_transport_of_first_stopped_arrays
#print axioms PeakFlat.ManyFrequencyBlocks.many_factors_in_far_spectrum

#print axioms PeakFlat.AnisotropicGaussian.gaussian_fourier_comp_lower
#print axioms PeakFlat.PositiveGaussianForm.positive_form_root
#print axioms PeakFlat.ArrayGaussianCovariance.gaussianCovariance_quadratic
#print axioms PeakFlat.ArrayGaussianCovariance.gaussianCovariance_uniform_bounds
#print axioms PeakFlat.UniformGaussianL1.uniform_L1_of_core_and_annulus
#print axioms PeakFlat.UniformCentralArray.actual_array_uniform_central_band
#print axioms PeakFlat.ActualCoreFrequency.actual_uniform_core_with_dilated_cutoff
#print axioms PeakFlat.ActualFrequencyEnvelopes.actual_normalized_array_annulus_bound
#print axioms PeakFlat.ActualCentralPositivity.actual_central_positivity

#print axioms PeakFlat.ArraySubgaussianTail.vector_sum_subgaussian
#print axioms PeakFlat.StoppedShiftBounds.prefix_offset_norm
#print axioms PeakFlat.StoppedShiftLaw.actual_prefix_offsets_subgaussian
#print axioms PeakFlat.ActualArrayTail.actual_array_tail
#print axioms PeakFlat.PolynomialBarrierTails.uniform_barrier_for_gaussian_shifts
#print axioms PeakFlat.PolynomialBarrierTails.unit_ball_upper_by_weight
#print axioms PeakFlat.PolynomialBarrierTails.exists_barrier_contraction
#print axioms PeakFlat.ActualArrayRecursion.first_stopped_array_measure
#print axioms PeakFlat.ActualArrayRecursion.first_stopped_smallBall

#print axioms PeakFlat.DiscretePrefixIntegral.indexLaw_pi_integral
#print axioms PeakFlat.FiniteShiftKernel.kernel_weight_bounds
#print axioms PeakFlat.ActualStoppedIteration.actual_prefix_kernel_probability
#print axioms PeakFlat.ActualStoppedIteration.actual_prefix_kernel_window
#print axioms PeakFlat.ActualStoppedIteration.actual_prefix_shift_gaussian
#print axioms PeakFlat.GeometricSmallBall.geometric_probability_barrier
#print axioms PeakFlat.GeometricSmallBall.geometric_to_all_radii
#print axioms PeakFlat.GeometricSmallBall.geometric_loss_linear_in_defect
#print axioms PeakFlat.ActualPrefixCap.prefix_small_ball_from_actual_window
#print axioms PeakFlat.ActualWindowBound.actual_band_weighted_bound

#print axioms PeakFlat.UniformStrongBlockCount.uniform_many_large_blocks
#print axioms PeakFlat.DifferenceBlockCounts.at_least_two_from_zero_sum
#print axioms PeakFlat.StrongAnnulusWitness.strong_annulus_witness
#print axioms PeakFlat.WeightedArrayDefect.actual_array_window_defect_uniform
#print axioms PeakFlat.ExponentialStrongDefect.strong_window_defect_uniform
#print axioms PeakFlat.ScaledSimilarityClosure.prefixRows_child_stays_in_ratio_interval
#print axioms PeakFlat.ScaledSimilarityClosure.factored_adjoint_norm

#print axioms PeakFlat.UniformCentralArray.actual_array_uniform_central_band_and_bound
#print axioms PeakFlat.ActualCoreFrequency.actual_uniform_core_for_card_tending
#print axioms PeakFlat.ActualCentralPositivity.actual_central_position_and_bound_for_card_tending
#print axioms PeakFlat.NormalizedSimilarityFamily.family_prefix_stable
#print axioms PeakFlat.NormalizedFamilyEnergy.family_uniform_energy
#print axioms PeakFlat.FamilyCentralEnvelope.family_central_and_global
#print axioms PeakFlat.FamilySpatialBounds.uniform_family_spatial_bounds
#print axioms PeakFlat.ConcreteArraySmallBallCap.concrete_array_small_ball_cap
#print axioms PeakFlat.IdentityArrayLaw.identity_array_is_scaled_convolution
#print axioms PeakFlat.ConvolutionMaxUpper.convolution_max_ball_upper

#print axioms PeakFlat.DifferenceArrayLaw.difference_adjoint_norm_has_two
#print axioms PeakFlat.DifferenceArrayLaw.difference_array_is_scaled_difference
#print axioms PeakFlat.DifferenceMomentUpper.difference_max_ball_upper
#print axioms PeakFlat.DifferenceMomentUpper.uniform_fourier_moment_from_difference
#print axioms PeakFlat.ActualSpectrumUpperRate.upper_spectrum_exponent_from_collisions
#print axioms PeakFlat.ActualSpectrumUpperRate.normalized_spectrum_upper_from_actual_differences
#print axioms PeakFlat.FractalConcentrationInputs.convolution_max_ball_of_centered_ifs
#print axioms PeakFlat.FractalConcentrationInputs.upper_spectrum_rate_of_centered_ifs

#print axioms PeakFlat.RenewalWordSummability.renewal_edge_summable
#print axioms PeakFlat.RenewalWordSummability.word_deviation_sq_summable
#print axioms PeakFlat.RenewalWordSummability.equal_endpoint_phase_sq_summable
#print axioms PeakFlat.PhaseIntegerDistance.nearest_integer_square_summable
#print axioms PeakFlat.PisotTraceLattice.eventual_integer_completed_trace
#print axioms PeakFlat.PeriodicExponentialGauge.periodic_limit_of_lag_exponent
#print axioms PeakFlat.CompletedTraceGauge.periodic_phase_of_completed_trace
#print axioms PeakFlat.MarkovMinorization.minorized_center_contract
#print axioms PeakFlat.MarkovMinorization.forced_geometric_induction

#print axioms PeakFlat.MixedMarkovConvergence.forced_markov_exponential_convergence
#print axioms PeakFlat.PrimitiveMarkovBlocks.forced_primitive_convergence
#print axioms PeakFlat.RenewalGaugeCocycle.gauge_edge_of_limits
#print axioms PeakFlat.RenewalGaugeCocycle.gauge_period_from_neutral_word
#print axioms PeakFlat.RenewalGaugeCocycle.gauged_renewal_error
#print axioms PeakFlat.TransitMarkovKernel.timed_forcing_bound
#print axioms PeakFlat.ActualGaugedRenewalMixing.gauged_renewal_mixes

#print axioms PeakFlat.PositiveMarkovPowers.accessible_consecutive_returns_positive_power
#print axioms PeakFlat.SignedReturnPrimitivity.positive_power_of_signed_unit
#print axioms PeakFlat.TransitWalks.letter_base_walk
#print axioms PeakFlat.LabeledRenewalPrimitivity.actual_transit_kernel_positive_power
#print axioms PeakFlat.FiniteStationaryProbability.finite_stationary_probability
#print axioms PeakFlat.DiscreteClockWords.discrete_clock_transit_positive
#print axioms PeakFlat.LabeledRenewalMixing.labeled_gauged_fourier_mixes

#print axioms PeakFlat.ClockCentralPower.label_power_is_central_shift
#print axioms PeakFlat.NeutralWordPhaseLag.neutral_return_phase_lag
#print axioms PeakFlat.IntegerPeriodicTraceGauge.integer_periodic_gauge_of_completed_trace
#print axioms PeakFlat.SimultaneousPeakGauge.simultaneous_unit_gauge
#print axioms PeakFlat.RealizedGaugeCocycle.realized_unit_cocycle
#print axioms PeakFlat.IdentifyRenewalLimit.identify_common_geometric_limit
#print axioms PeakFlat.PathPhaseTelescoping.localized_phase_limit
#print axioms PeakFlat.MarkovUniformLanding.uniform_landing_of_positive_power
#print axioms PeakFlat.PeakComponentHeight.component_height_at_limit

#print axioms PeakFlat.ActualSpectrumPackingLower.actual_spectrum_packing
#print axioms PeakFlat.BinomialSpectrumAsymptotic.binomial_thickening_lower_log
#print axioms PeakFlat.LogarithmicPackingCounts.center_radius_eventually
#print axioms PeakFlat.LogarithmicPackingCounts.subset_peak_eventually
#print axioms PeakFlat.ActualLowerVolumeRate.actual_lower_log_from_geometric_peaks
#print axioms PeakFlat.NormalizedLowerSpectrum.centered_ifs_actual_spectrum_coefficient_from_peaks
#print axioms PeakFlat.BlockSandwichRank.scalar_from_one_probe
#print axioms PeakFlat.LabeledPhaseTransfer.products_difference

#print axioms PeakFlat.PaddedPhaseGauge.genuine_edge_exponential_localization
#print axioms PeakFlat.IntegerPhaseTails.omitted_phase_product_error
#print axioms PeakFlat.CrossBlockPhaseTails.left_cross_tail
#print axioms PeakFlat.CrossBlockPhaseTails.right_cross_tail
#print axioms PeakFlat.PrimitiveMixingOperator.primitive_power_rank_one
#print axioms PeakFlat.LocalizedBlockRankOne.localized_block_near_rank_one
#print axioms PeakFlat.MultipeakTransferBound.multipeak_block_operator_trim
#print axioms PeakFlat.UniformMultipeakTrim.block_trim_geometric
#print axioms PeakFlat.RankOneProductLower.near_rank_one_product_lower
#print axioms PeakFlat.OperatorPackingSpectrum.geometric_peaks_from_rank_one_transfers

#print axioms PeakFlat.FiniteTransferResidual.transfer_drop_terminal_limit
#print axioms PeakFlat.GaugedFiniteTransfer.gauged_transfer_phase_limit
#print axioms PeakFlat.ActualMultifrequencyRenewal.timed_multifrequency_recurrence
#print axioms PeakFlat.ActualFourierTransferLimit.true_gauged_fourier_transfer_limit
#print axioms PeakFlat.MultifrequencyGaugeProduct.gauged_multipeak_eq
#print axioms PeakFlat.ActualMultiGaugePacking.actual_product_phase_fourier_limit
#print axioms PeakFlat.FiniteTransferPartition.blocks_exact
#print axioms PeakFlat.PeakWindows.windows_control
#print axioms PeakFlat.PeakWindows.windows_lengths_sum
#print axioms PeakFlat.TransferProbeTail.tail_drop_probe_limit
#print axioms PeakFlat.LimitRankOnePacking.actual_geometric_peaks_from_final_blocks
#print axioms PeakFlat.TimedUnweightedTransfer.unweighted_products_eq_kernel_power

#print axioms PeakFlat.LocalizedClockVolume.volume_coefficient_from_localized_clock
#print axioms PeakFlat.LocalizedClockVolume.volume_coefficient_of_zero_peak
#print axioms PeakFlat.PeaksFromLocalizedClock.actual_peaks_from_localized_clock
#print axioms PeakFlat.ActualSingleBlockConvergence.actual_central_block_tendsto
#print axioms PeakFlat.EventuallyWindowRankOne.eventual_window_rank_factors
#print axioms PeakFlat.TimedUnweightedTransfer.unweighted_products_near_projection

#print axioms PeakFlat.RadiusCover.realVolume_le_unitCover
#print axioms PeakFlat.RadiusCover.unitCover_le_volume_of_thickening
#print axioms PeakFlat.CoverFourierPower.count_power_from_moment
#print axioms PeakFlat.CoverExponent.lower_volume_le_lower_cover
#print axioms PeakFlat.CoverExponent.upper_cover_exponent_from_collisions
#print axioms PeakFlat.NormalizedCoverSpectrum.normalized_cover_of_volume_and_collisions
#print axioms PeakFlat.LocalizedClockCover.unit_cover_coefficient_from_localized_clock
#print axioms PeakFlat.LocalizedClockCover.unit_cover_coefficient_of_zero_peak

#print axioms PeakFlat.ClockFrequencyOrbit.clock_adjoint_shift
#print axioms PeakFlat.ClockFrequencyOrbit.discrete_clock_radius
#print axioms PeakFlat.ClockFrequencyOrbit.discrete_clock_decay
#print axioms PeakFlat.StoppedFourierDomination.actual_stopped_fourier_norm
#print axioms PeakFlat.ClockCommonPeakHeight.common_height_from_stopped_extremizers
#print axioms PeakFlat.CenterClockExtremizers.center_extremizing_sequence
#print axioms PeakFlat.DiscreteClockPeakHeight.actual_discrete_clock_peak_height
#print axioms PeakFlat.DiscreteClockEarlyPhase.early_discrete_edge_decay
#print axioms PeakFlat.ActualLocalizedGauge.actual_localized_gauge_of_periodic_edges
#print axioms PeakFlat.LocalizedDiscreteClock.localized_clock_of_discrete_periodic_edges
#print axioms PeakFlat.DiscreteClockSpectrum.volume_and_cover_from_discrete_periodic_edges

#print axioms PeakFlat.ActualNeutralClockLag.central_neutral_clock_word
#print axioms PeakFlat.ActualNeutralClockLag.square_summable_genuine_neutral_lags
#print axioms PeakFlat.PeriodicEdgesFromTraces.actual_periodic_edges_of_trace_certificates
#print axioms PeakFlat.DiscreteClockTraceInput.genuine_periodic_edges_of_discrete_trace_input
#print axioms PeakFlat.FourierGaugeTranslation.translate_similarity_measure
#print axioms PeakFlat.FourierGaugeTranslation.local_positive_edge_translate
#print axioms PeakFlat.RecoverLocalizedGauge.recover_localized_edge_gauge
#print axioms PeakFlat.ContractingAnchor.affine_fixed_point_of_adjoint_contraction
#print axioms PeakFlat.LocalizedDiscreteTraces.localized_clock_of_discrete_traces
#print axioms PeakFlat.DiscreteTraceSpectrum.volume_and_cover_from_discrete_traces

#print axioms PeakFlat.MeshMaxMass.entropy_upper_from_occupied
#print axioms PeakFlat.MeshMaxMass.entropy_lower_from_max_ball
#print axioms PeakFlat.MeshInfinityDimensions.centered_ifs_infinity_deficit_upper
#print axioms PeakFlat.InfinityDeficitRoot.centered_ifs_infty_root_upper
#print axioms PeakFlat.InfinityDeficitRoot.centered_ifs_infty_root_of_zero_peak
#print axioms PeakFlat.MeshShannonCollision.pair_collision_from_matching_cells
#print axioms PeakFlat.MeshShannonDimensions.centered_ifs_shannon_deficit_upper
#print axioms PeakFlat.ShannonDeficitExact.centered_ifs_shannon_root_exact

#print axioms PeakFlat.MultiCollisionBlocks.collBlock_two_nonzero
#print axioms PeakFlat.MultiCollisionLaw.actual_array_is_scaled_multiDifference
#print axioms PeakFlat.MultiCollisionLaw.same_mesh_multi_collision
#print axioms PeakFlat.MultiCollisionCap.actual_multi_collision_max_ball
#print axioms PeakFlat.FiniteRenyiOrders.renyi_le_shannon
#print axioms PeakFlat.FiniteRenyiOrders.renyi_antitone
#print axioms PeakFlat.MeshRenyiCollision.integer_renyi_entropy_from_multi_ball
#print axioms PeakFlat.MeshRenyiDimensions.centered_ifs_renyi_deficit_upper
#print axioms PeakFlat.RenyiDeficitExact.centered_ifs_renyi_root_exact

#print axioms PeakFlat.SubunitRenyiOrders.shannon_le_subunit_renyi
#print axioms PeakFlat.SubunitRenyiOrders.subunit_renyi_le_log_card
#print axioms PeakFlat.MeshSubunitDimensions.centered_ifs_subunit_deficit_upper
#print axioms PeakFlat.SubunitRenyiDeficits.centered_ifs_subunit_root_bounds
#print axioms PeakFlat.HausdorffMeasureFromBall.local_ball_bound_implies_dimH
#print axioms PeakFlat.DyadicBallPotential.finite_dyadic_potential
#print axioms PeakFlat.HausdorffFromDyadic.dimH_positive_of_difference_cap
#print axioms PeakFlat.ConvolutionHausdorffLower.centered_ifs_positive_set_hausdorff_lower
#print axioms PeakFlat.HausdorffRate.centered_ifs_hausdorff_root_bounds

#print axioms PeakFlat.PositiveBlockTests.testExpectation_mean_bounds
#print axioms PeakFlat.PhaseTestTail.true_phase_bad_mass
#print axioms PeakFlat.SignedLocalClock.true_signed_local_phase_limit
#print axioms PeakFlat.FiniteClockPaths.complex_path_transfer
#print axioms PeakFlat.IndependentSignedTests.jointTestMoment_expansion
#print axioms PeakFlat.TruePhaseTestLimit.true_independent_phase_test_limit
#print axioms PeakFlat.ClockPathBlocks.path_sum_join
#print axioms PeakFlat.ClockPathClipping.norm_pathProduct_sub_pathProduct_le
#print axioms PeakFlat.ActualRieszCells.actual_occupied_phase_test
#print axioms PeakFlat.LargestCellFromPhaseTest.infinity_dimension_from_lacunary_phase_tests
#print axioms PeakFlat.SynchronousClockPaths.jointTestMoment_sync
#print axioms PeakFlat.BlockExpectation.summed_blockProduct
#print axioms PeakFlat.BlockTestStability.clipped_block_test_expectations
#print axioms PeakFlat.ReadingsFromClippedPaths.actual_clipped_block_reading
#print axioms PeakFlat.ClockPathTestBounds.whole_path_test_moments
#print axioms PeakFlat.LocalClockTailError.clipped_joint_path_error
#print axioms PeakFlat.IndependentBlockMean.joint_block_conditional_mean
#print axioms PeakFlat.TrueLocalizedTestBounds.true_localized_phase_test_moments

#print axioms PeakFlat.QuantitativeLocalizedGauge.quantitative_localized_gauge_of_periodic_edges
#print axioms PeakFlat.QuantitativeBlockProbe.central_block_true_probe_error
#print axioms PeakFlat.QuantitativeBlockRank.central_blocks_geometric_rank_one
#print axioms PeakFlat.ActualQuantitativeClockRows.actual_raw_block_geometric_row
#print axioms PeakFlat.LinearClockWidth.linear_clock_width_both_errors
#print axioms PeakFlat.ClockLargestCellRate.clock_largest_cell_deficit_lower
#print axioms PeakFlat.SubunitPhaseGroups.subunit_group_mass_bound
#print axioms PeakFlat.GoodBadMeshCells.good_bad_cells_uniform_phase_bounds
#print axioms PeakFlat.SubunitCellEntropyFromTests.actual_subunit_entropy_from_negative_tests
#print axioms PeakFlat.ClockSubunitRate.clock_subunit_deficit_lower
#print axioms PeakFlat.PolynomialDeficitRoot.root_exact_from_polynomial_lower
#print axioms PeakFlat.PositiveClockDimensionRoots.clock_infinity_exact_root
#print axioms PeakFlat.PositiveClockDimensionRoots.clock_subunit_exact_root
#print axioms PeakFlat.EventualFiniteCovers.fullCover_ae
#print axioms PeakFlat.EventualFiniteCovers.fullCover_dimH_le

#print axioms PeakFlat.LacunaryGoodCovers.good_cover_complement_mass
#print axioms PeakFlat.LacunaryGoodCovers.good_cover_of_lacunary_negative_tests
#print axioms PeakFlat.DyadicMeshCoverRate.dyadic_mesh_cover_of_power_bounds
#print axioms PeakFlat.DyadicMeshCoverRate.full_dyadic_cover_dimH
#print axioms PeakFlat.DyadicPackingMeasure.ambient_has_packing_rate
#print axioms PeakFlat.DyadicPackingMeasure.full_dyadic_cover_has_packing_rate
#print axioms PeakFlat.PackingMeasureComparison.hausdorff_pack_measure_bounds
#print axioms PeakFlat.PackingMeasureComparison.packingUpperDim_le_rate
#print axioms PeakFlat.ClockPackingRate.clock_hausdorff_packing_deficits_lower
#print axioms PeakFlat.PositiveClockMeasureRoots.clock_measure_dimension_exact_roots
#print axioms PeakFlat.PositiveClockMeasureRoots.zero_height_packing_from_hausdorff
#print axioms PeakFlat.QuantitativeDiscreteTraceClock.quantitative_clock_of_discrete_traces
#print axioms PeakFlat.DiscreteTraceDimensions.dimension_roots_from_discrete_traces

#print axioms PeakFlat.PeakProjectionGeometry.stop_small_transverse
#print axioms PeakFlat.PeakProjectionMeasure.peakHeight_orthogonal_reduction
#print axioms PeakFlat.PeakProjectionSystem.project_selfsimilar_law
#print axioms PeakFlat.FixedComponentReduction.fixedSpace_scaled_commutes
#print axioms PeakFlat.IdentityComponentQuotient.finite_fixed_rotation_range
#print axioms PeakFlat.ActualProjectionReduction.actual_ifs_orthogonal_reduction
#print axioms PeakFlat.PeakProjectionClock.local_clock_orthogonal_lift
#print axioms PeakFlat.ProjectedDiscreteTraceClock.actual_clock_from_projected_discrete_traces
#print axioms PeakFlat.ProjectedClockEndpoints.all_projected_clock_dimension_roots
#print axioms PeakFlat.ProjectedClockEndpoints.all_projected_clock_spectrum_coefficients

#print axioms PeakFlat.AlgebraicTraceCompletion.completed_trace_exists_from_embeddings
#print axioms PeakFlat.FiniteTraceCompletion.arithmetic_input_of_trace_blocks
#print axioms PeakFlat.PisotConjugacyBlocks.clock_trace_input_from_pisot_blocks
#print axioms PeakFlat.DiscreteLogarithmicClock.clock_ratios_from_discrete_log
#print axioms PeakFlat.DiscreteRotationGeneration.signed_words_from_dense_generation
#print axioms PeakFlat.NoSmallOperatorSubgroups.eq_one_of_all_powers_small
#print axioms PeakFlat.FiniteCompactOperatorImage.compact_hom_range_finite_of_kills_component
#print axioms PeakFlat.FiniteProjectedClockKernel.projected_group_is_discrete
#print axioms PeakFlat.ProjectedClockPairs.signed_generation_of_reduced_pairs
#print axioms PeakFlat.RestrictedSimilarityRepresentation.actual_fixed_pairs_finite_kernel

#print axioms PeakFlat.UnitaryEigenSplit.orthogonal_invariant_eigenline
#print axioms PeakFlat.UnitaryScalarExpansion.finite_unitary_scalar_expansion
#print axioms PeakFlat.RealUnitaryComplexification.complexifiedUnitary_iterate
#print axioms PeakFlat.RealOrbitExpansion.real_scaled_orthogonal_expansion
#print axioms PeakFlat.ClockLagExponentialSum.clock_lag_exponential_sum
#print axioms PeakFlat.ExponentialLagClassification.classified_clock_lags
#print axioms PeakFlat.ClockFromPisotClassification.projected_clock_from_pisot_tuple_classification
#print axioms PeakFlat.RajchmanOrientationBridge.transverse_limit_of_wedge_decay
#print axioms PeakFlat.ClosedLogRange.discrete_of_closed_proper_log_range

#print axioms PeakBridge.rounding_error_geometric
#print axioms PeakBridge.clock_lags_geometric
#print axioms PeakBridge.PeakSystem.bounded_correlation
#print axioms PeakBridge.PeakSystem.pair_stop
#print axioms PeakBridge.PeakSystem.relative_exclusion
#print axioms PeakBridge.PeakSystem.separated_direction
#print axioms PeakBridge.ScaledAction.powers_meet
#print axioms PeakBridge.ScaledAction.group_separated
#print axioms PeakBridge.ScaledAction.discrete_log
#print axioms PeakBridge.PeakSystem.orbit_reduction
#print axioms PeakBridge.actual_clock
#print axioms PeakBridge.centered_endpoints
#print axioms PeakBridge.Grid.renyi_translate
#print axioms PeakBridge.Grid.shannon_translate
#print axioms PeakBridge.Grid.infinity_translate
#print axioms PeakBridge.Grid.hausdorff_translate
#print axioms PeakBridge.Grid.packing_translate
#print axioms PeakBridge.convolution_translate
#print axioms PeakBridge.uncenter
#print axioms PeakBridge.support_bound
#print axioms PeakBridge.flattening_fin
#print axioms PeakBridge.fourier_peak_flattening
