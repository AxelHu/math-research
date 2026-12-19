import TraceCompletion
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/trace-completion/Audit.lean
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
    if (`TraceCompletion).isPrefixOf mod then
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
  unless m == 2 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants; {audit.axioms}"

#print axioms TraceCompletion.cyclic_norm
#print axioms TraceCompletion.product_test
#print axioms TraceCompletion.field_polar
#print axioms TraceCompletion.field_radical
#print axioms TraceCompletion.initial
#print axioms TraceCompletion.diagonal
#print axioms TraceCompletion.offdiag
#print axioms TraceCompletion.twisted_polar
#print axioms TraceCompletion.twisted_radical
#print axioms TraceCompletion.iter_shift
#print axioms TraceCompletion.transpose
#print axioms TraceCompletion.radical_kernel
#print axioms TraceCompletion.graph_obstruction
#print axioms TraceCompletion.CoordinateWidth.displayedMapWidth
#print axioms TraceCompletion.CoordinateWidth.quadraticGraphSidon
#print axioms TraceCompletion.CoordinateWidth.signCollision

#print axioms TraceCompletion.CoordinateWidth.commonZero
#print axioms TraceCompletion.CoordinateWidth.hyperplaneSidon_iff
