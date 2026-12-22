import EntropySubgroups

open EntropySubgroups

/-! Entropies are in nats. The label laws can have repeated signal values. -/

#print EntropyIncrements.Gauss.weight
#print EntropyIncrements.Gauss.countableEntropy
#print EntropyIncrements.Gauss.subsetEntropy
#print EntropyIncrements.Gauss.iidEntropy
#print Cover.Y
#print deficit
#print countableDoubling
#print countableGap
#print Away
#print loss
#print incrementLoss

#check finite_packing
#check packing
#check exponential_loss
#check power_saving
#check loss_power_bound
#check mean_deletion
#check iid_increment
#check Orders.away_prime_iff
#check prime_increment
#check subgroup_of_shortfall

#print axioms packing
#print axioms loss_power_bound
#print axioms mean_deletion
#print axioms iid_increment
#print axioms prime_increment
#print axioms subgroup_of_shortfall

/-! Structural and analytic ingredients, including the truncation step. -/

#check Cover.first_packing
#check Core.exists_small_difference_set
#check Spectrum.near_zero_characters
#check Model.exists_finite_model
#check Model.exists_concentrated_character
#check Heat.h_derivative
#check Circle.projected
#check Circle.J_unit
#check Circle.h_part_le
#check Circle.coarse
#check Circle.saturation
#check Circle.block_areas
#check Circle.window_comparison
#check Window.tail_bound
#check Window.compact_bound
#check Window.packing
#check Circle.character_packing
#check cut_eventually_separated
#check cut_doubling_tendsto
#check Orders.countableDoubling_le_sum_deficit
#check Orders.away_iid_succ

/-! Minimum sum entropy for finite groups, allowing zero mass atoms. -/

#print Section.IsLaw
#print Section.H
#print Section.conv
#print Section.Hsum
#print Profile.minimum
#print Profile.bench
#print Profile.sep
#print Profile.gap
#print Profile.rate
#print Profile.discount

#check Profile.minimum_attained
#check Profile.minimum_exact
#check Profile.gap_lower
#check Profile.gap_upper
#check Profile.gap_pos
#check Profile.criterion

#print axioms Profile.minimum_exact
#print axioms Profile.gap_lower
#print axioms Profile.gap_upper
#print axioms Profile.criterion

/-! The quotient construction and both sources of strictness. -/

#check Section.exists_step
#check Section.Step.below
#check Section.Step.lift_pair
#check Residue.h_lower
#check Residue.exists_h_eq
#check Theta.log_gap
#check Theta.law_second_le
#check Loss.rowLoss_nonneg
#check Loss.wrap_cost
#check Loss.balance
#check Loss.cyclic_pair
