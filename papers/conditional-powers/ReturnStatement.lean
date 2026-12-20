import ConditionalPowers

/-!
# Compact rotations, return approximations and images of sets

The original similarities determine both the neutral labels and the
identity component. The fixed auxiliary family in `return_lemma` is
independent of the observation point and of the requested time.
The observations, derivative ranks and projected laws determine the
scores in the set statements.

The two external measure inputs are exactness of projected laws and
the variational formula for a restricted product law on a neighborhood
of the original attractor. For analytic maps the covering estimate on
affine slices is assumed. The affine conclusions prove that estimate.
Section data enter the graph applications, not the set statements.
The last endpoint uses lower semicontinuity of the projected dimensions
in addition to their exactness. It proves the existence of a minimizing
test for every admissible restricted system.
-/

#check ConditionalPowers.OriginalReturnClass.midpoint
#check ConditionalPowers.OriginalReturnClass.generators
#check ConditionalPowers.OriginalReturnClass.rotation_apply
#check ConditionalPowers.OriginalReturnClass.rotation_prod
#check ConditionalPowers.OriginalRotationTopology.compact
#check ConditionalPowers.OriginalReturnClass.dense_loops
#check ConditionalPowers.OriginalReturnClass.neutral_iff
#check ConditionalPowers.OriginalReturnClass.dense_component
#check ConditionalPowers.OriginalReturnClass.finite_rotations
#check ConditionalPowers.OriginalReturnProducts.Sources.restricted
#check ConditionalPowers.OriginalReturnProducts.Sources.approximants
#check ConditionalPowers.OriginalReturnProducts.Sources.restricted_sets
#check ConditionalPowers.OriginalRotationTopology.step_pow_error
#check ConditionalPowers.OriginalRotationTopology.power_hit
#check ConditionalPowers.OriginalRotationTopology.finite_components
#check ConditionalPowers.OriginalReturnClass.finite_parts
#check ConditionalPowers.OriginalReturnClass.sufficient_mono
#check ConditionalPowers.OriginalReturnClass.return_lemma
#check ConditionalPowers.OriginalReturnProducts.Sources.marginal_systems
#check ConditionalPowers.OriginalReturnClass.recover
#check ConditionalPowers.OriginalReturnInformation.chain
#check ConditionalPowers.OriginalReturnInformation.lower
#check ConditionalPowers.OriginalReturnInformation.entropy_ceiling
#check ConditionalPowers.OriginalReturnInformation.upper_slope
#check ConditionalPowers.OriginalReturnInformation.near
#check ConditionalPowers.OriginalReturnInformation.orthogonal_bounds
#check ConditionalPowers.OriginalReturnProducts.Sources.Samples.near
#check ConditionalPowers.OriginalReturnProducts.Sources.simultaneous
#check ConditionalPowers.OriginalReturnInformation.bounded_label_entropy
#check ConditionalPowers.OriginalReturnInformation.finite_net
#check ConditionalPowers.OriginalReturnInformation.dyadic
#check ConditionalPowers.OriginalReturnProducts.Sources.Axes.translate
#check ConditionalPowers.OriginalReturnProducts.Sources.Axes.fibre_count
#check ConditionalPowers.OriginalReturnProducts.Sources.Axes.margin
#check ConditionalPowers.OriginalReturnProducts.Sources.Axes.whole_zero
#check ConditionalPowers.OriginalReturnProducts.Sources.Axes.price_glb
#check ConditionalPowers.OriginalReturnProducts.Sources.Axes.value_lub
#check ConditionalPowers.OriginalReturnProducts.Sources.Axes.entropy_bound
#check ConditionalPowers.OriginalReturnProducts.Sources.Axes.packing
#check ConditionalPowers.OriginalReturnProducts.Sources.Axes.local_box
#check ConditionalPowers.OriginalReturnProducts.Sources.Axes.sets
#check ConditionalPowers.OriginalReturnInformation.mesh_floor
#check ConditionalPowers.OriginalReturnInformation.mesh_limit
#check ConditionalPowers.OriginalReturnProducts.Sources.affine_cover
#check ConditionalPowers.OriginalReturnProducts.Sources.Test.preserve
#check ConditionalPowers.OriginalReturnProducts.Sources.Test.rank_change
#check ConditionalPowers.OriginalReturnProducts.Sources.Axes.price_change
#check ConditionalPowers.OriginalReturnProducts.Sources.Axes.value_change
#check ConditionalPowers.OriginalReturnProducts.Sources.Family.raw_eq
#check ConditionalPowers.OriginalReturnProducts.Sources.Axes.placed_formula
#check ConditionalPowers.OriginalReturnProducts.Sources.Axes.affine_box
#check ConditionalPowers.OriginalReturnProducts.Sources.Axes.dimensions
#check ConditionalPowers.OriginalReturnProducts.Sources.Axes.set_value
#check ConditionalPowers.OriginalReturnProducts.Sources.Axes.affine_value
#check ConditionalPowers.OriginalReturnProducts.Sources.Axes.box_value
#check ConditionalPowers.OriginalReturnProducts.Sources.Axes.affine_limit

#print axioms ConditionalPowers.OriginalRotationTopology.finite_components
#print axioms ConditionalPowers.OriginalReturnClass.return_lemma
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.simultaneous
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.Axes.sets
#print axioms ConditionalPowers.OriginalReturnInformation.mesh_limit
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.affine_cover
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.Axes.affine_box
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.Axes.set_value
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.Axes.affine_value
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.Axes.box_value
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.Axes.affine_limit

#check ConditionalPowers.OriginalReturnInformation.rank_stable
#check ConditionalPowers.OriginalReturnProducts.Sources.Axes.parameters_compact
#check ConditionalPowers.OriginalReturnProducts.Sources.Axes.asTest_onto
#check ConditionalPowers.OriginalReturnProducts.Sources.Axes.rank_lsc
#check ConditionalPowers.OriginalReturnProducts.Sources.Axes.continuous_quotient
#check ConditionalPowers.OriginalReturnProducts.Sources.Axes.test_lsc
#check ConditionalPowers.OriginalReturnProducts.Sources.Axes.minimum
#check ConditionalPowers.OriginalReturnProducts.Sources.Axes.variational

#print axioms ConditionalPowers.OriginalReturnProducts.Sources.Axes.minimum
#print axioms ConditionalPowers.OriginalReturnProducts.Sources.Axes.variational
