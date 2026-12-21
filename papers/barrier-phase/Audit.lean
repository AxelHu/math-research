import BarrierPhase
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Check the whole namespace. Only
compiler-generated recursion helpers of total definitions may be partial. -/

open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut m := 0
  let mut count := 0
  let mut proof := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`BarrierPhase).isPrefixOf mod then
      let mut n := 0
      let mut t := 0
      for name in data.constNames do
        let some ci := env.checked.get.find? name | throwError "missing {name}"
        if ci.isUnsafe then throwError "unsafe {name}"
        if ci.isPartial then
          let .str parent "_unsafe_rec" := name | throwError "partial {name}"
          let some (.defnInfo body) := env.checked.get.find? parent |
            throwError "no definition for {name}"
          unless body.safety == .safe do throwError "non-total {parent}"
          logInfo m!"compiler auxiliary: {name}"
        else
          for dep in ci.getUsedConstantsAsSet do
            if let .str _ "_unsafe_rec" := dep then
              throwError "{name} uses compiler auxiliary {dep}"
        match ci with
        | .axiomInfo _ => throwError "axiom {name}"
        | .thmInfo _ => t := t+1
        | _ => pure ()
        let (_, st) := ((CollectAxioms.collect name).run env).run audit
        audit := st
        n := n+1
      logInfo m!"module: {mod} constants: {n} proof constants: {t}"
      m := m+1
      count := count+n
      proof := proof+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 30 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {count} declarations / {proof} proof constants, {audit.axioms}"

#print axioms BarrierPhase.Step.wave_margin
#print axioms BarrierPhase.Step.margins
#print axioms BarrierPhase.Step.Lower.corrected
#print axioms BarrierPhase.Valid.lower
#print axioms BarrierPhase.Family.weighted
#print axioms BarrierPhase.Family.val_tendsto
#print axioms BarrierPhase.Family.lower_at_zero
#print axioms BarrierPhase.Family.eventual_lower
#print axioms BarrierPhase.Family.contract
#print axioms BarrierPhase.Family.eventual_upper
#print axioms BarrierPhase.Family.bounded_error
#print axioms BarrierPhase.Tree.block_prob
#print axioms BarrierPhase.Family.reach_prob
#print axioms BarrierPhase.Family.rays_eq
#print axioms BarrierPhase.Family.alive_eq
#print axioms BarrierPhase.Family.alive_measurable
#print axioms BarrierPhase.Family.actual_survival
#print axioms BarrierPhase.Family.linear_barrier
#print axioms BarrierPhase.Family.linear_log_error
#print axioms BarrierPhase.Twins.constant
#print axioms BarrierPhase.Twins.actual
#print axioms BarrierPhase.Valid.interval
#print axioms BarrierPhase.Valid.sqrt_cost
#print axioms BarrierPhase.WidthFlow.reciprocal
#print axioms BarrierPhase.WidthFlow.three_widths
#print axioms BarrierPhase.Density.dyadic_log_limit
#print axioms BarrierPhase.Density.prod_adjacent
#print axioms BarrierPhase.Density.identify_from_masses
