import CutOverlaps

/-!
# Reading the holomorphic and conformal arguments

Chapter 5 of *Exact overlaps and dimension for stationary measures and
conformal attractors* uses both the complex projective group and a
holomorphic change of coordinates. The first group of checks traces
that change back to the original maps. The next two follow a random
report to the point and the entropy at fine scales. The final checks
belong to the spherical setting of Chapter 6.
-/

open CutOverlaps

-- 5.1.1 and 5.2.1–5.2.5. In particular the connector is chosen at a
-- prescribed length before returning to the original chart.
#check History.Sets.free_system
#check History.Sets.distinct_map_pressure
#check PlaceSelect.Corridor.allowed
#check Connector.positive
#check Connector.prescribed
#check PlaceSelect.Projective.original_chart

-- 5.3.1, 5.4.1 and 5.5.1. Labels are maps even when spellings repeat.
#check History.Sets.Shield.Plan.guard
#check History.Disks.Reading.reverse
#check History.Sets.Scan.Sampled.actual

-- 5.7.1. An estimate uniform over the admissible packets, then a
-- construction of packets and the limit under uniform translation.
#check History.Sets.Scan.Sampled.applied
#check History.Sets.Scan.Sampled.constructed
#check History.Sets.Scan.Sampled.translated_info
#check History.Sets.Scan.Sampled.profile_eq
#check History.Sets.Scan.Sampled.profile_limit
#check History.Sets.Scan.Sampled.tailCost_zero

-- 6.1.1, 6.2.1–6.2.2, 6.4.1 and 6.4.3.
#check Lorentz.OpenFamily.dense_representation
#check Lorentz.OpenFamily.quadric_dense
#check Lorentz.OpenFamily.affine_dense
#check Lorentz.Pulse.derivative_law
#check Lorentz.Pulse.field_eq
#check Lorentz.Pulse.rank_formula
#check Lorentz.OpenFamily.all_lengths
#check PlaceSelect.Flags.Escape.code_escape
