import SeparatedIndicators.CallsDual
import SeparatedIndicators.PhaseModel
import SeparatedIndicators.PhaseTransition

/-!
Reader for the finite pricing tests and their extension to a model
with an arbitrary family of prefix constraints. For the latter the
hypotheses include existence of optimizers and the explicit lower
bound from the all-label law. The final block checks the algebra
of a transition with a distinguished predecessor, conditional on
the stated price and prefix inequalities.
-/

open SeparatedIndicators.Cubic

#check all_thresholds
#check weak_dual
#check draw_cost
#check lift_cost
#check tag_slack
#check prefix_repair
#check floor_price
#check rise
#check step_bounds
#check move
#check model_rise

#check Transition.tail_identity
#check Transition.price_identity
#check Transition.predecessor_bound
#check Transition.reduction
#check Transition.realizing_prefixes
#check Transition.gain_shift
#check Transition.optimal_gain
#check Transition.reciprocal
#check Transition.cylinder_error
#check Transition.cylinder_gaps
#check Transition.first_slope_gap
