import DividedQuintic
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/divided-quintic/Audit.lean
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
    if (`DividedQuintic).isPrefixOf mod then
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
  unless m == 7 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants; {audit.axioms}"

#print axioms DividedQuintic.Odd.beta_pick
#print axioms DividedQuintic.Odd.extract
#print axioms DividedQuintic.Odd.ratio
#print axioms DividedQuintic.wronskian_dvd
#print axioms DividedQuintic.wronskian
#print axioms DividedQuintic.Odd.square_ratio
#print axioms DividedQuintic.Odd.projective
#print axioms DividedQuintic.mixed
#print axioms DividedQuintic.change_frame
#print axioms DividedQuintic.chart_lane
#print axioms DividedQuintic.polar
#print axioms DividedQuintic.weighted
#print axioms DividedQuintic.expansion
#print axioms DividedQuintic.axis_contact
#print axioms DividedQuintic.local_orders
#print axioms DividedQuintic.single
#print axioms DividedQuintic.double
#print axioms DividedQuintic.no_axes
#print axioms DividedQuintic.one_axis
