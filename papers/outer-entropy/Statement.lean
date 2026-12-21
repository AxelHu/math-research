import OuterEntropy

/-! Formal inputs for the exterior information and resampling paper.
The countable pruning and last-crossing estimates do not require a
shift action. The lattice estimates are independent of the probability law. -/

open OuterEntropy

#check Pruning.simultaneous
#check Pruning.variation
#check Pruning.exists_maximal
#check upper_minimum
#check LastCrossing.finite_bound
#check LastCrossing.countable_bound
#check Brackets.movingBrackets
#check Brackets.cubeAt
#check CubicCounts.card_cube
#check CubicCounts.card_cube_sdiff_translate_le
#check CubicCounts.card_box
#check CubicCounts.card_fittingStarts_le

#print axioms Pruning.simultaneous
#print axioms LastCrossing.countable_bound
#print axioms Brackets.movingBrackets
#print axioms Brackets.cubeAt
#print axioms CubicCounts.card_cube_sdiff_translate_le
#print axioms CubicCounts.card_fittingStarts_le
