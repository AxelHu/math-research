import CutOverlaps

/-!
# One observation and a finite list of tests

The measure formula in Chapter 6 of *Exact overlaps and dimension
for stationary measures and conformal attractors* is already proved
for the original process. The intermediate statements below are also
proved independently of the final entropy identity.
-/

open CutOverlaps

-- 6.3.1. The input is a stationary source with the forward property.
#check Lorentz.Core.full_measure

-- 6.3.2. First separate a translation after a prefix. Then choose a
-- finite set of words uniformly over the admissible parameters.
#check Lorentz.Scope.separation
#check Lorentz.Scope.directions
#check Lorentz.Scope.Normal
#check Lorentz.Scope.adjusted
#check Lorentz.Scope.Usable
#check Lorentz.Scope.perturbations
#check Lorentz.Scope.table

-- 6.3.3. The error is controlled throughout a fixed open neighborhood.
-- The bound on entropy follows from the conditional cost of this report.
#check Lorentz.Survey.expand
#check Lorentz.Survey.hidden
#check Lorentz.Survey.precision

-- 6.3.4. The probability refers to the actual marginal on words. One
-- prefix works for every pair of lengths and every reference point.
#check Lorentz.Survey.visible
#check Lorentz.Survey.everyone
#check Lorentz.Survey.screen
#check Lorentz.Survey.localization

-- 6.4.2. Only the degrees in which the original family has unbounded
-- gaps require a shared output plane. Finite multipliers are allowed.
#check PlaceSelect.Slopes.cuts
#check PlaceSelect.Slopes.Planes
#check PlaceSelect.Slopes.quotient
