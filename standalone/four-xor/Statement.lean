module

import FourXor

/-! # Entry points for the four-player construction

Inspect the definitions, including the success condition and classical
test class, alongside the headline statements.
-/

#print FourGame.PerfectFor
#print FourSupport.Wins
#print FourSupport.reduced
#print FourXor.SpectralBound
#print FourAnalysis.bias
#print FourLower.Signs
#print FourLower.signBias

#check FourXor.separation
#check FourXor.arbitrarily_small
#print axioms FourXor.separation
#print axioms FourXor.arbitrarily_small

#check FourCount.exists_triple
#check FourAlgebra.exists_pair
#check FourAlgebra.GoodPair.angle_polarizations
#check FourAlgebra.exact_minimum
#check FourGame.four_player
#check FourReverse.of_commuting
#check FourReverse.finite_of_commuting
#check FourReverse.tensor_iff
#print FourReverse.CommutingEigen
#check FourClasses.Square.correspondence
#check FourClasses.Admissible.no_four
#check FourClasses.part_minima
#check FourClasses.rho_commutator
#check FourSupport.perfect_blocks
#check FourDimension.local_dimension
#check FourDimension.multiplicity
#check FourDimension.eigenvalue_bound
#check FourClasses.Represents.bounds
#check FourResults.all_quadratic
#check FourResults.repetition
#check FourResults.repeated_rank_witness

#print FourAnalysis.Inverse
#check FourAnalysis.Inversion.genuine_inverse
#check FourAnalysis.Inversion.genuineCost_eq
#check FourAnalysis.Inversion.genuine_roots
#print axioms FourAnalysis.Inversion.genuine_inverse
#print axioms FourReverse.finite_of_commuting
#print axioms FourDimension.multiplicity
#print axioms FourResults.repetition
