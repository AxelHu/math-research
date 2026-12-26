import CutOverlaps

/-!
# Six steps in the argument for stationary similarities

Read with Sections 2.2, 2.4, 2.5, 2.10 and 2.11 of *Exact overlaps
and dimension for stationary measures and conformal attractors*.
The two ambient tests distinguish the smallest minimizing subspace from
all other subspaces. The example in arbitrary dimension uses a single set
of maps while the process varies. The last two statements concern one
restriction for all directions and one coloring for all scales.
-/

open CutOverlaps
open CutOverlaps.History.Junction

-- 2.2.2. One sequence of sets, chosen before the marked blocks and tests.
#check Slots.Typical.resample
#print Slots.Typical.sections

-- 2.4.1–2.4.2. Pick any origin in the affine span, even for a singleton.
#check Dictionary.MetricCode.Ambient.normal
#print Dictionary.MetricCode.Ambient.Criterion
#check Dictionary.MetricCode.Ambient.Criterion.excess
#check Dictionary.MetricCode.Ambient.zero_rotations
#check Dictionary.MetricCode.Ambient.low_dimension

-- 2.5.1. The normalizations in the two separation assertions give
-- the same finite number of common states.
#check Opposite.result
#check Opposite.planar
#print Opposite.Construction
#print Opposite.Witness

-- 2.10.1. Both intrinsic and quotient versions, with measurable selectors.
#check Delete.deletion
#check Delete.quotient
#print Delete.Result

-- 2.11.1. Even words in different probability bins can be compared.
-- The entropy condition on line quotients can be dropped for D < 1.
#print Exchange.Data
#print Exchange.Spelling
#print Exchange.Projected
#check Exchange.share
#check Exchange.axes
#check Exchange.rigid
#check Exchange.inflexible
#check Exchange.select_covers
#check Exchange.annuli
#check Exchange.backward
