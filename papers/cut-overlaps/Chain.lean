import CutOverlaps

/-!
# From collisions to distinct products

Intermediate results of Chapter 4 of *Exact overlaps and dimension
for stationary measures and conformal attractors*.
-/

open CutOverlaps

-- 4.2.1–2. Coordinate-dependent collision costs and many comparisons.
#check DistinctPressure.CollisionSum.entropy_le_of_product_collision
#check Rows.many

-- 4.3.1. Detect a finite family of coordinate changes from the original system.
#check History.Markers.recognize
#check History.Markers.real_markers

-- 4.4.1 and 4.5.1. The two transfer estimates.
#check Recover.transfer
#check Chime.transfer

-- 4.6.1–2. Changing scales and adding independent real variables.
#check History.Switch.change_of_scale
#check GateGrowth.General.random_laws

-- 4.9.1. Ordinary grids, with a common error for all deeper observations.
#check History.Ordinary.packetError_zero
#check History.Ordinary.packet
#check History.Ordinary.tail
#check History.Trial.Plan.actual_tail

-- 4.10.1. A common label and one subsequence for every superlinear depth.
#check History.Trial.base_label
#check History.Visible.labelled
#check History.Visible.superlinear

-- 4.11.1. A single splicing experiment with arbitrary target weights.
#check History.Trial.weighted_splice
#check History.Trial.original_splice

-- 4.13.1–2. Real selection and a common partition for all the places.
#check PlaceSelect.Pencil.real_selection
#check PlaceSelect.Pencil.simultaneous

-- 4.14.1–2. Two posterior samples and the entropy of their labels.
#check History.Posterior.Template.sandwich
#check History.Posterior.Range.labels
#check History.Posterior.Range.pure
