import CutOverlaps

/-!
# One observation for every test

Read with Theorems 2.11.1 and 2.12.1 of *Exact overlaps and dimension
for stationary measures and conformal attractors*. Start at `together`
to see which objects can be fixed before the scale, center and competing
packet are specified. The same experiment also works after restriction
to any sufficiently large measurable set.
-/

open CutOverlaps.History.Junction.Mission

-- The single observation and its conditional law.
#print Experiment
#check Experiment.live
#check Experiment.positive
#print Experiment.Tests
#check Experiment.test

-- Simultaneous tests and the link with retained covers.
#print Valid
#check packets
#check quotient
#check together

-- The inverse condition alone controls the rotation average.
#check arc
#check cost_length
#check timing
