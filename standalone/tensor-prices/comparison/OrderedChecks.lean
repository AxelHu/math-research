module

import OrderedTranslation
import OrderedGluing
import OrderedFibers

/-! Entry points for ordered cancellation and power bounds. -/

namespace OrderedPhases

theorem linear_power_bound {X J : Type} [Fintype X] [Fintype J] [DecidableEq X]
    [Nonempty J] {p : ℕ} [Fact p.Prime] [AddCommGroup X] [Module (ZMod p) X]
    (A : J → X →ₗ[ZMod p] ZMod p) {τ : ℝ} (ht : 0 < τ) :
    Power.Uniform (readout A) τ :=
  Power.Fibers.uniform_any (linear_lifts A) ht

#print Lifts
#print Power.Uniform
#print Power.Six.Coefficients
#check linear_lifts
#check linear_power_bound
#check Power.Fibers.uniform_any
#check Power.Residues.optimal
#check Power.Six.optimal
#check shortest_criterion

#print axioms linear_lifts
#print axioms linear_power_bound
#print axioms Power.Fibers.uniform_any
#print axioms Power.Residues.optimal
#print axioms Power.Six.optimal
#print axioms shortest_criterion

end OrderedPhases
