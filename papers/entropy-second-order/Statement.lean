import EntropySecondOrder

/-! Inspect the hypotheses and definitions behind the main results. -/

open EntropyIncrements EntropyIncrements.Gauss EntropyIncrements.Gauss.Factors

#print countableAtom
#print countableEntropy
#print weight
#print subsetEntropy
#print iidEntropy
#print RealData.activeWeight

#print EntropySecondOrder.splice
#print EntropySecondOrder.corrected

/-! Fractional packings and all orders. -/
#check EntropySecondOrder.finite_splice
#check EntropySecondOrder.fractional_splice
#check EntropySecondOrder.fractional_splice_eq_iff
#check EntropySecondOrder.fractional_corrected
#check EntropySecondOrder.fractional_corrected_strict
#check EntropySecondOrder.fractional_second_order
#check EntropySecondOrder.fractional_second_order_strict
#check EntropySecondOrder.iid_power_step
#check EntropySecondOrder.iid_power_strictMono
#check EntropySecondOrder.iid_increment
#check EntropySecondOrder.iid_uniform

/-! Unrelated pairs with a common sum distribution. -/
#print Factor
#print Factor.L
#print Factor.H
#print Factor.same
#print Law.Same
#print Factor.conditional
#print Law.variance
#print Criterion
#check criterion_of_conditional
#check EntropySecondOrder.convolution_splice
#check EntropySecondOrder.convolution_splice_eq_iff
#check EntropySecondOrder.convolution_corrected
#check EntropySecondOrder.convolution_corrected_strict
#check EntropySecondOrder.variance_second_order
#check EntropySecondOrder.variance_second_order_strict
#check EntropySecondOrder.variance_alternatives

/-! From the Gaussian comparison to the finite and countable laws. -/
#check EntropySecondOrder.Coherent.riccati
#check EntropySecondOrder.Coherent.averaging
#check EntropySecondOrder.Flow.occupation
#check EntropySecondOrder.Path.compare
#check EntropySecondOrder.Signal.comparison
#check EntropySecondOrder.Signal.test_comparison
#check EntropySecondOrder.Block.estimate
#check EntropySecondOrder.Estimate.limit
#check EntropySecondOrder.factor_estimate
#check EntropySecondOrder.splice_power
#check EntropySecondOrder.same_equality

/-! A concrete integer-valued product, uniform in the deletion order. -/
#print EntropySecondOrder.Example.lattice
#print EntropySecondOrder.Example.Sparse.freq
#print EntropySecondOrder.Example.Sparse.digit
#print EntropySecondOrder.Example.Sparse.masses
#print EntropySecondOrder.Example.Sparse.inputs
#print EntropySecondOrder.Example.ε
#print EntropySecondOrder.Example.rate
#print EntropySecondOrder.Example.Sparse.deficit
#print EntropySecondOrder.Example.floorValue
#check EntropySecondOrder.Example.Noise.Separate.entropy_loss
#check EntropySecondOrder.Example.floor_gt_one
#check EntropySecondOrder.Example.admissible
#check EntropySecondOrder.Example.lower_tail
#check EntropySecondOrder.Example.deletion_example
