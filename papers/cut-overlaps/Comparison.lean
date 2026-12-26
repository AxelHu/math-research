import CutOverlaps

/-!
# Comparison tables and rotation groups

Read a table supplied at a particular length in Chapters 3 and 4.
Compare the two rotation labels in Chapter 2 and the descriptions of
the Lie algebra in Appendix A.
-/

open CutOverlaps
open CutOverlaps.Dictionary.MetricCode

-- The local equations along the designated paths suffice.
#check Tandem.Route
#check Tandem.Table
#check Tandem.of_action
#check Tandem.of_local
#check Tandem.Table.longer

-- Each statement applies at the supplied length itself.
#check Tandem.Table.holomorphic
#check Tandem.Table.interval
#check Tandem.Table.plane
#check Tandem.Table.tube
#check Tandem.Table.many
#check Tandem.Table.many_tube

-- The subgroup of differences contains the full commutator subgroup.
#check History.Junction.Rotor.derived_le_differences
#check CompactTurn.letter_dense
#check CompactTurn.kernel_le_differences

-- The small-ball dimension is the real dimension of this Lie algebra.
#check Gauge.tangent
#check Gauge.dimension
#check Infinitesimal.exponential_criterion
#check Infinitesimal.regular
#check Infinitesimal.logarithms
#check Infinitesimal.generated
#check Infinitesimal.component_eq

-- The orthogonal splitting uses the trace form. Its proof and the bracket
-- identities are independent of the local inverse of the exponential.
#check Infinitesimal.trace_square
#check Infinitesimal.central_iff
#check Infinitesimal.fixed
#check Infinitesimal.central_of_fixed
#check Infinitesimal.decomposition
#check Infinitesimal.perfect
#check Infinitesimal.identities
