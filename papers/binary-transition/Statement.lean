import BinaryTransition

/-!
# The two finite bounds in Proposition 3.1

The index type is any finite set. An event is a finite set of assignments
to its Boolean coordinates. For every face with free set t, the cardinality
is bounded by 2^((1-γ)|t|). The law p is positive and sums to one.
Minorizes p univ fair (1-r) is the cross-multiplied conditional lower bound
(1-r)/2 for each bit after fixing all the other bits.

Under 0 < γ ≤ 1 and 0 ≤ r < 1 the exponent is endpoint a B D in bits.
Here a = bitRate (1-r) γ, B = 1-γ and D = 1-b with b = bits (1+r²).
With v = max (D-a) B take the larger of a exp(-B/a) and
(a+v-B)/(2 exp((v-(D-a))/a)). The entropy cap at every layer is proved
from the original counts. Natural logarithms are used internally.
No tensor limit or integer cutoff occurs in the proof.
-/

#check DependentOverlaps.Reveal.Minorizes
#check BinaryTransition.fair
#check BinaryTransition.row_collision
#check BinaryTransition.fiber_collision
#check BinaryTransition.entropy_increment
#check BinaryTransition.entropy_budget
#check BinaryTransition.layer_budget
#check BinaryTransition.face_entropy
#check BinaryTransition.tangent
#check BinaryTransition.finite_rate
#check BinaryTransition.fair_test
#check BinaryTransition.endpoint
#check BinaryTransition.binary_section_bound
