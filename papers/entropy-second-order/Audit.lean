import EntropySecondOrder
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
    if (`EntropySecondOrder).isPrefixOf mod then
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
  unless m == 93 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {count} declarations / {proof} proof constants, {audit.axioms}"

#print axioms EntropySecondOrder.convolution_splice
#print axioms EntropySecondOrder.convolution_splice_eq_iff
#print axioms EntropySecondOrder.convolution_corrected
#print axioms EntropySecondOrder.convolution_corrected_strict
#print axioms EntropySecondOrder.variance_alternatives
#print axioms EntropySecondOrder.fractional_splice
#print axioms EntropySecondOrder.fractional_splice_eq_iff
#print axioms EntropySecondOrder.finite_splice
#print axioms EntropySecondOrder.fractional_corrected
#print axioms EntropySecondOrder.fractional_corrected_strict
#print axioms EntropySecondOrder.fractional_second_order
#print axioms EntropySecondOrder.fractional_second_order_strict
#print axioms EntropySecondOrder.iid_power_strictMono
#print axioms EntropySecondOrder.iid_increment
#print axioms EntropySecondOrder.iid_uniform
#print axioms EntropySecondOrder.Example.deletion_example
#print axioms EntropySecondOrder.Example.floor_gt_one
#print axioms EntropySecondOrder.Example.lower_tail
#print axioms EntropySecondOrder.Coherent.riccati
#print axioms EntropySecondOrder.Coherent.averaging
#print axioms EntropySecondOrder.Flow.occupation
#print axioms EntropySecondOrder.Path.compare
#print axioms EntropySecondOrder.Signal.test_comparison
#print axioms EntropySecondOrder.Block.estimate
#print axioms EntropySecondOrder.factor_estimate
#print axioms EntropySecondOrder.ratio_strict
#print axioms EntropySecondOrder.Example.Noise.Separate.entropy_loss
#print axioms EntropySecondOrder.Example.factor_bound
