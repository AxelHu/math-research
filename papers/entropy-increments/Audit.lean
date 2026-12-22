import EntropyIncrements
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
    if (`EntropyIncrements).isPrefixOf mod then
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
  unless m == 83 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {count} declarations / {proof} proof constants, {audit.axioms}"

#print axioms EntropyIncrements.Gauss.Factors.bell_log_bound
#print axioms EntropyIncrements.Gauss.Factors.posterior_log
#print axioms EntropyIncrements.Gauss.Factors.sample_log
#print axioms EntropyIncrements.Gauss.Factors.Law.test_limit
#print axioms EntropyIncrements.Gauss.Factors.Law.test_cap
#print axioms EntropyIncrements.Gauss.Factors.Factor.gain_eq
#print axioms EntropyIncrements.Gauss.Factors.Factor.gain_bounds
#print axioms EntropyIncrements.Gauss.Factors.Factor.increment_limit
#print axioms EntropyIncrements.Gauss.Factors.Factor.gain_integral
#print axioms EntropyIncrements.Gauss.Factors.Factor.pair_test
#print axioms EntropyIncrements.Gauss.Factors.Criterion.cap_bound
#print axioms EntropyIncrements.Gauss.Factors.Criterion.common_M
#print axioms EntropyIncrements.Gauss.Factors.Criterion.integrated
#print axioms EntropyIncrements.Gauss.Factors.Criterion.realization
#print axioms EntropyIncrements.Gauss.Factors.Criterion.strict
#print axioms EntropyIncrements.Gauss.Factors.Factor.coeff_test
#print axioms EntropyIncrements.Gauss.Factors.Factor.coeff_min
#print axioms EntropyIncrements.Gauss.Factors.convolution_power
#print axioms EntropyIncrements.Gauss.Factors.convolution_power_eq_iff
#print axioms EntropyIncrements.Gauss.Factors.Factor.correlation_lower
#print axioms EntropyIncrements.Gauss.Factors.Factor.correlation_strict
#print axioms EntropyIncrements.Gauss.Factors.Factor.correlation_eq_iff
