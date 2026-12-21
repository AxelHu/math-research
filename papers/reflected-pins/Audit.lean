import ReflectedPins
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/reflected-pins/Audit.lean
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
    if (`ReflectedPins).isPrefixOf mod then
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
  unless m == 98 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, {audit.axioms}"

#print axioms ReflectedPins.Path.linear_explicit
#print axioms ReflectedPins.Path.linear_barrier
#print axioms ReflectedPins.Path.combined_barrier
#print axioms ReflectedPins.Trace.linear_charge
#print axioms ReflectedPins.Trace.combined_charge
#print axioms ReflectedPins.SampleTrace.linear_bound
#print axioms ReflectedPins.Rows.delta_paid
#print axioms ReflectedPins.Rows.horizon
#print axioms ReflectedPins.Rows.usable
#print axioms ReflectedPins.Path.rounded_barrier
#print axioms ReflectedPins.Nearby.rounded_excluded
#print axioms ReflectedPins.Rows.improved
#print axioms ReflectedPins.Trace.rounded
#print axioms ReflectedPins.Trace.integer_charge
#print axioms ReflectedPins.Path.uniform_barrier
#print axioms ReflectedPins.Path.finite_test
#print axioms ReflectedPins.Path.barrier
#print axioms ReflectedPins.Sample.rows
#print axioms ReflectedPins.Sample.terminal
#print axioms ReflectedPins.Sliding.variation
#print axioms ReflectedPins.Path.sample
#print axioms ReflectedPins.Rows.finite_charge
#print axioms ReflectedPins.gamma_candidate
#print axioms ReflectedPins.gamma_bound
#print axioms ReflectedPins.Trace.optimized
#print axioms ReflectedPins.SampleTrace.trace
#print axioms ReflectedPins.baseline
#print axioms ReflectedPins.Nearby.explicit
