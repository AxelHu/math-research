import CutOverlaps

/-!
# Reading analytic maps and comparing two histories

Chapter 3 of *Exact overlaps and dimension for stationary measures
and conformal attractors*. The report statements below follow from
the entropy formula. The proof of the formula in this library does
not import them.
-/

open CutOverlaps

-- 3.1.1. The derivative obstruction includes the entropy estimate.
#check Line.Obstruction.fixed_point

-- 3.2.1 and 3.2.2. Normalized coordinates and the common fixed point example.
#check DiskExamples.coordinate
#check DiskExamples.example_on_disk

-- 3.5.1 and 3.6.1. The exact product is an admissible report at both scales.
#check History.Reporting.interval
#check History.Reporting.plane

-- 3.7.1. A single good event before choosing the report and target partition.
#check History.Cube.line_tree
#check History.Cube.plane_tree
#check History.Cube.axis_tree
#check History.Cube.curve_tree

-- 3.8.1 and 3.9.1. Prescribed disks for the two models.
#check History.Upper.from_interval
#check History.Upper.disks
#check HolomorphicOverlaps.DomainSystem.prescribed

-- 3.10.1 and 3.10.2. The edge estimate and the lift to copies.
#check Canopy.graph_additive
#check Canopy.graph
#check Canopy.copies_additive
#check Canopy.copies

-- 3.11.1. Propagation and the cost of the remaining letters.
#check Tandem.interval_of_gap
#check Tandem.disk_of_gap
