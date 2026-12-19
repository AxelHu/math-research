import ResonantClocks
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/resonant-clocks/Audit.lean
CollectAxioms traverses types and proof terms, including imported dependencies.
The separate leanchecker --fresh command replays declarations in a clean kernel.
-/

open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut m := 0
  let mut k := 0
  let mut ts := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`ResonantClocks).isPrefixOf mod then
      let mut n := 0
      let mut t := 0
      for name in data.constNames do
        let some ci := env.checked.get.find? name | throwError "missing {name}"
        if ci.isUnsafe then throwError "unsafe {name}"
        match ci with
        | .axiomInfo _ => throwError "axiom {name}"
        | .thmInfo _ => t := t+1
        | _ => pure ()
        let (_, st) := ((CollectAxioms.collect name).run env).run audit
        audit := st
        n := n+1
      logInfo m!"module: {mod} constants: {n} proof constants: {t}"
      m := m+1
      k := k+n
      ts := ts+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 62 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants; {audit.axioms}"

#print axioms ResonantClocks.split_classes
#print axioms ResonantClocks.posterior_tail
#print axioms ResonantClocks.charge_labels
#print axioms ResonantClocks.simplex_probe
#print axioms ResonantClocks.robust_probe
#print axioms ResonantClocks.terminal_test
#print axioms ResonantClocks.composed_difference
#print axioms ResonantClocks.rank_transfer
#print axioms ResonantClocks.rank_family
#print axioms ResonantClocks.gauged_edge
#print axioms ResonantClocks.gauged_path
#print axioms ResonantClocks.terminal_coset
#print axioms ResonantClocks.bridge_move
#print axioms ResonantClocks.bridge_variance
#print axioms ResonantClocks.move_cost
#print axioms ResonantClocks.energy_from_net
#print axioms ResonantClocks.first_preserves
#print axioms ResonantClocks.all_trials
#print axioms MultiplicativeConvolutions.renewal_balance
#print axioms MultiplicativeConvolutions.retained_le
#print axioms MultiplicativeConvolutions.decoding_bound

#print axioms ResonantClocks.ProductDimension.exact_local_pi
#print axioms ResonantClocks.Resonance.cross_iff_clock
#print axioms ResonantClocks.Resonance.comm_equivalence
#print axioms ResonantClocks.Resonance.synchronized
#print axioms ResonantClocks.ScalarPrice.minimum_attained

#print axioms ResonantClocks.LabelPrice.subspace_rank_gap
#print axioms ResonantClocks.LabelPrice.maximum_rank_gap
#print axioms ResonantClocks.LabelPrice.substitute_quotient_minimum
#print axioms ResonantClocks.ReturnClock.sqrt_error_over_count
#print axioms ResonantClocks.ReturnClock.return_clock_rate
#print axioms ResonantClocks.ReturnVariance.mean_abs_le_sqrt_variance
#print axioms ResonantClocks.ReturnVariance.pairwise_return_variance
#print axioms ResonantClocks.ReturnVariance.rounded_pairwise_return_error
#print axioms ResonantClocks.CodedEscape.infinite_avoidance
#print axioms ResonantClocks.CodedEscape.escape
#print axioms ResonantClocks.Sublevel.large_slope
#print axioms ResonantClocks.Sublevel.jet_bound
#print axioms ResonantClocks.Sublevel.unit_sphere
#print axioms ResonantClocks.Sublevel.ae_nonzero
#print axioms ResonantClocks.GenericRank.analytic_minor
#print axioms ResonantClocks.GenericRank.simultaneous
#print axioms ResonantClocks.LabelTests.stable_iff
#print axioms ResonantClocks.LabelTests.countable_class_prices
#print axioms ResonantClocks.LabelTests.typical_minima
#print axioms ResonantClocks.LabelTests.class_quotients
#print axioms ResonantClocks.LabelTests.derivative_price
#print axioms ResonantClocks.LabelTests.regrouped_derivative
#print axioms ResonantClocks.LabelTests.product_minimum
#print axioms ResonantClocks.LabelTests.price_submodular
#print axioms ResonantClocks.LabelTests.quotient_submodular
#print axioms ResonantClocks.LabelTests.countable_least
#print axioms ResonantClocks.LabelTests.typical_kernel
#print axioms ResonantClocks.LabelTests.canonical_observation
#print axioms ResonantClocks.LabelTests.canonical_strict
#print axioms ResonantClocks.LabelTests.free_row_count
#print axioms ResonantClocks.LabelTests.strict_tests
#print axioms ResonantClocks.LabelTests.analytic_closure
#print axioms ResonantClocks.LabelTests.class_closure
#print axioms ResonantClocks.Factor.of_kernel
#print axioms ResonantClocks.LabelTests.class_factor
#print axioms ResonantClocks.LabelTests.universal_factor
#print axioms ResonantClocks.Joint.compact
#print axioms ResonantClocks.Joint.nearby
#print axioms ResonantClocks.Joint.product
