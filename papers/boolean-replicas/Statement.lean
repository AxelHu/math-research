import BooleanReplicas

/-! The finite argument for the sparse sample estimate in Section 2.
Both the conditioning step and the layer summation are explicit. -/

open BooleanReplicas

#check normalized
#check resample
#check pathwise
#check sum_over_max
#check replica_bound
#check profile_sum
#check charge_prefix
#check truncated_moment
#check layer_replica_bound

#print axioms sum_over_max
#print axioms truncated_moment
#print axioms layer_replica_bound
