import MultiplicativeConvolutions
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/multiplicative-convolutions/Audit.lean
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
    if (`MultiplicativeConvolutions).isPrefixOf mod then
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
  unless m == 156 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants; {audit.axioms}"

#print axioms MultiplicativeConvolutions.reversed_eq_one
#print axioms MultiplicativeConvolutions.renewal_balance
#print axioms MultiplicativeConvolutions.exact_rate
#print axioms MultiplicativeConvolutions.retained_le
#print axioms MultiplicativeConvolutions.grids_nest
#print axioms MultiplicativeConvolutions.one_bad_shift
#print axioms MultiplicativeConvolutions.swap_preserves
#print axioms MultiplicativeConvolutions.common_window
#print axioms MultiplicativeConvolutions.decoding_bound
#print axioms MultiplicativeConvolutions.Letter.distinct_exchange
#print axioms MultiplicativeConvolutions.Letter.fresh_coin
#print axioms MultiplicativeConvolutions.Letter.middle_swap
#print axioms MultiplicativeConvolutions.Letter.split_code
#print axioms MultiplicativeConvolutions.phase_count
#print axioms MultiplicativeConvolutions.ac_of_summable_bands
#print axioms MultiplicativeConvolutions.rank_loss
#print axioms MultiplicativeConvolutions.weighted_cut

#print axioms MultiplicativeConvolutions.ProductObservation.derivative_probe
#print axioms MultiplicativeConvolutions.ProductObservation.maximal_rank
#print axioms MultiplicativeConvolutions.ProductObservation.analytic_observation
#print axioms MultiplicativeConvolutions.ProductObservation.positive_product_of_ac
#print axioms MultiplicativeConvolutions.ProductObservation.reduce_scalar_criterion
#print axioms MultiplicativeConvolutions.ProductObservation.drop_constant_factor

#print axioms MultiplicativeConvolutions.SeparatedHausdorffNets.abundant_compact_separated_nets
#print axioms MultiplicativeConvolutions.SeparatedSubsystemCylinders.separated_subsystem_of_net
#print axioms MultiplicativeConvolutions.PrefixFrostmanMass.frostman_of_prefix_scales
#print axioms MultiplicativeConvolutions.CompactSubsystemDimension.codedLaw_lower_dimension
#print axioms MultiplicativeConvolutions.UniformSubsystemLaw.codedLaw_selfsimilar
#print axioms MultiplicativeConvolutions.ApproximateBySeparatedSubsystem.separated_subsystem_near_dimH
#print axioms MultiplicativeConvolutions.SetProductReduction.set_product_from_measure_theorem
#print axioms MultiplicativeConvolutions.UniformPolynomialWitness.uniform_polynomial_mass
#print axioms MultiplicativeConvolutions.StationaryLawInfiniteSupport.infinite_support_of_nontrivial_stationary
#print axioms MultiplicativeConvolutions.AnalyticBasisJets.compact_basis_jet_bounds
#print axioms MultiplicativeConvolutions.DirectionalTaylorRemainder.directional_taylor_remainder
#print axioms MultiplicativeConvolutions.DiagonalTaylorRescaling.witness_from_diagonal_taylor_error
#print axioms MultiplicativeConvolutions.PartitionSublevelIteration.power_bound_of_partition_witnesses
#print axioms MultiplicativeConvolutions.MultilinearTaylorPolynomial.taylorPoly_ne_zero_of_jet
#print axioms MultiplicativeConvolutions.CompactTaylorCoefficients.nonvanishing_taylorCoefficients
#print axioms MultiplicativeConvolutions.UniformAnalyticMassLoss.uniform_local_mass_witness
#print axioms MultiplicativeConvolutions.BernoulliPrefixLaw.mass_prependWord_image
#print axioms MultiplicativeConvolutions.FirstClockCut.fresh_letters_by_next_cut
#print axioms MultiplicativeConvolutions.StoppedCylinders.stopped_partition
#print axioms MultiplicativeConvolutions.IndependentStoppedTails.joint_event_mass
#print axioms MultiplicativeConvolutions.ActualClockRescaling.actual_stopped_clock_identity
#print axioms MultiplicativeConvolutions.UniformCylinderWitness.good_cylinder_enlargement
#print axioms MultiplicativeConvolutions.CoarseCutRefinement.events_local_at_early_cut_are_late_unions
#print axioms MultiplicativeConvolutions.CodedPolynomialExclusions.uniform_fixed_depth_polynomial_exclusions
#print axioms MultiplicativeConvolutions.ActualCylinderLoss.uniform_analytic_cylinder_loss
#print axioms MultiplicativeConvolutions.ProductCutRefinement.late_cells_refine_product_masks
#print axioms MultiplicativeConvolutions.StoppedCalendarPowerBound.stopped_calendar_power_law
#print axioms MultiplicativeConvolutions.ActualStoppedProductIdentity.actual_product_cell_identity
#print axioms MultiplicativeConvolutions.CodedSublevelPowerLaw.coded_power_bound_from_uniform_witness
#print axioms MultiplicativeConvolutions.GlobalAnalyticSublevel.global_analytic_sublevel
#print axioms MultiplicativeConvolutions.SpareFixedPointExchange.two_letters_with_distinct_reversal
#print axioms MultiplicativeConvolutions.FairCoinFourier.finiteFourier_norm
#print axioms MultiplicativeConvolutions.InfiniteSparseFourier.infinite_selected_cosine_factors
#print axioms MultiplicativeConvolutions.SparseCosineBudget.logarithmic_bad_phase_bound
#print axioms MultiplicativeConvolutions.VariableBadPhaseCount.variable_bad_link_count
#print axioms MultiplicativeConvolutions.SmallBadPatternCount.variable_bad_links_real_bound
#print axioms MultiplicativeConvolutions.SparseCalendarGroups.independent_empty_groups_exponential
#print axioms MultiplicativeConvolutions.CalendarBlocksLaw.iid_blocks_of_disjoint_slots
#print axioms MultiplicativeConvolutions.ActualSparseSpectrum.actual_sparse_spectrum_cover
#print axioms MultiplicativeConvolutions.SparseUnitIntervalCover.fixed_radius_unit_intervals
#print axioms MultiplicativeConvolutions.SparseAsymptoticBudget.bound_cover_budget_by_power
#print axioms MultiplicativeConvolutions.OrderedSparseRepresentatives.count_nonselected
#print axioms MultiplicativeConvolutions.OriginalCalendarEmptyGroups.original_calendar_empty_bound
#print axioms MultiplicativeConvolutions.SingleArmSparseExceptional.sparse_cover_at_good_calendar
#print axioms MultiplicativeConvolutions.SparseExceptionalLemma.sparse_exceptional_single_arm
#print axioms MultiplicativeConvolutions.SparseExceptionalAllArms.sparse_exceptional_all_arms
#print axioms MultiplicativeConvolutions.LocalDirectionalTaylor.directional_taylor_remainder_on
#print axioms MultiplicativeConvolutions.LocalTaylorCoefficients.local_nonvanishing_taylorCoefficients
#print axioms MultiplicativeConvolutions.LocalCylinderLoss.uniform_local_analytic_cylinder_loss
#print axioms MultiplicativeConvolutions.UniformStoppedCalendarSmallMass.stopped_calendar_bound_at_scale
#print axioms MultiplicativeConvolutions.UniformCodedSublevel.uniform_coded_power_bound_from_uniform_witness
#print axioms MultiplicativeConvolutions.CompactUniformAnalyticSublevel.compact_uniform_analytic_sublevel
#print axioms MultiplicativeConvolutions.FiniteAnalyticFamilySublevel.finite_analytic_family_sublevel
#print axioms MultiplicativeConvolutions.CompactUniformNonzeroTests.compact_finite_nonzero_tests
#print axioms MultiplicativeConvolutions.ActualRowMinors.nonzero_augmented_minor
#print axioms MultiplicativeConvolutions.ActualRowMinors.minor_zero_on_row_span
#print axioms MultiplicativeConvolutions.AnalyticRowMinors.compact_minor_distance_bound
#print axioms MultiplicativeConvolutions.RowSpaceTransversality.row_space_sublevel
#print axioms MultiplicativeConvolutions.ActualDifferentialRows.differentialMatrix_analytic
#print axioms MultiplicativeConvolutions.ActualDifferentialRows.differentialMatrix_mulVec
#print axioms MultiplicativeConvolutions.DifferentialTransversality.differential_row_distance_sublevel
#print axioms MultiplicativeConvolutions.SparseFourierBoxes.productSparseFourier_factor
#print axioms MultiplicativeConvolutions.SparseFourierBoxes.product_sparse_boxes
#print axioms MultiplicativeConvolutions.RowTubeBoxUnion.box_union_row_tubes
#print axioms MultiplicativeConvolutions.SlicedAnnularFourier.annular_slice_bound
#print axioms MultiplicativeConvolutions.CompactDifferentialBounds.compact_vecMul_bounds
#print axioms MultiplicativeConvolutions.CalendarFourierContinuity.continuous_product_calendar_fourier
#print axioms MultiplicativeConvolutions.ProbabilityBadSlices.product_probability_bad_slices
#print axioms MultiplicativeConvolutions.AnnularEventMeasurability.measurable_annularEvent
#print axioms MultiplicativeConvolutions.AnnularFourierEndpoint.annular_sparse_fourier_decay
#print axioms MultiplicativeConvolutions.ActualSpareSeriesSplit.code_eq_translation_series
#print axioms MultiplicativeConvolutions.ActualSpareSeriesSplit.code_exact_spare_split
#print axioms MultiplicativeConvolutions.ProductFibreReparameterization.map_product_preserve_fibres
#print axioms MultiplicativeConvolutions.ProductFibreReparameterization.orientBits_preserves
#print axioms MultiplicativeConvolutions.SparePairLaw.pickedWord_law
#print axioms MultiplicativeConvolutions.SpareLawResampling.actual_spare_pair_disintegration
#print axioms MultiplicativeConvolutions.RevealedLabelSparseNoise.measurable_labelNoise
#print axioms MultiplicativeConvolutions.IndependentNoiseDisintegration.lintegral_conditional_independent_noise
#print axioms MultiplicativeConvolutions.ActualSpareConditionalConvolution.actual_1d_spare_conditional_convolution

#print axioms MultiplicativeConvolutions.BlockedSpareResampling.actual_blocked_multiarm_disintegration
#print axioms MultiplicativeConvolutions.BlockedSpareResampling.blocked_spare_nontrivial

#print axioms MultiplicativeConvolutions.PhysicalRenewalKernel.kernel_semigroup
#print axioms MultiplicativeConvolutions.ActualStateCylinder.affine_original_state_identity

#print axioms MultiplicativeConvolutions.FourierSmallBallEnergy.actual_fourier_small_ball_energy

#print axioms MultiplicativeConvolutions.RetainedCylinderL1.smoothed_retained_cylinder_l1

#print axioms MultiplicativeConvolutions.ScaledBandTaylor.actual_scaled_coupled_smoothing_l1
#print axioms MultiplicativeConvolutions.DyadicAbsoluteContinuity.actual_ac_of_summable_dyadic_bands

#print axioms MultiplicativeConvolutions.CalendarConditionalExpectation.actual_calendar_condExp_word
#print axioms MultiplicativeConvolutions.PredictableCalendarDrift.bounded_predictable_drift_lower_tail
#print axioms MultiplicativeConvolutions.CalendarListInformation.list_information_ball_mass
#print axioms MultiplicativeConvolutions.RenewalIncomingBalance.original_word_renewal_balance
#print axioms MultiplicativeConvolutions.RenewalIncomingBalance.translate_incoming_cut_guard
#print axioms MultiplicativeConvolutions.FiniteClockStateCounts.advance_in_possibleStates
#print axioms MultiplicativeConvolutions.FiniteClockStateCounts.possibleStates_card
#print axioms MultiplicativeConvolutions.FiniteEntropyComparison.finite_encoding_loss
#print axioms MultiplicativeConvolutions.FiniteEntropyComparison.mean_log_price_is_entropy
#print axioms MultiplicativeConvolutions.RevealedClockDeterminesStop.revealed_cut_calendar_measurable
#print axioms MultiplicativeConvolutions.RevealedClockDeterminesStop.actual_calendar_posterior_simultaneous
#print axioms MultiplicativeConvolutions.SignedClockGroup.actual_clockGroup_advance
#print axioms MultiplicativeConvolutions.ClockHaarDensity.normalized_probability
#print axioms MultiplicativeConvolutions.MultiArmIncomingBalance.incomingWords_sum
#print axioms MultiplicativeConvolutions.SignedHaarStationarity.haar_stationary_integral
#print axioms MultiplicativeConvolutions.ClockOutgoingWeights.transitionIntegral_factor
#print axioms MultiplicativeConvolutions.NormalizedClockStationarity.normalized_stationary_integral
#print axioms MultiplicativeConvolutions.ClockActualWordCut.actualWords_translation
#print axioms MultiplicativeConvolutions.ClockWordCylinder.goodWords_partition
#print axioms MultiplicativeConvolutions.ClockWordCylinder.prefixCylinder_mass
#print axioms MultiplicativeConvolutions.ActualPhysicalStationarity.original_physical_stationarity
#print axioms MultiplicativeConvolutions.RenewalCouplingIntervals.volume_badTimes_le
