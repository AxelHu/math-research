import QuinticTrees
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/quintic-trees/Audit.lean
Only QuinticTrees and its submodules are local in this closure.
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
  let mut own := 0
  let mut ownTs := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`QuinticTrees).isPrefixOf mod then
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
      if (`QuinticTrees).isPrefixOf mod then
        own := own+n
        ownTs := ownTs+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 1 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, paper {own} declarations / {ownTs} proof constants; {audit.axioms}"

#print axioms QuinticTrees.demand
#print axioms QuinticTrees.capacity
#print axioms QuinticTrees.angularUnit
#print axioms QuinticTrees.angular
#print axioms QuinticTrees.angularCost
#print axioms QuinticTrees.terminal
#print axioms QuinticTrees.connector
#print axioms QuinticTrees.commonLine
#print axioms QuinticTrees.budget
#print axioms QuinticTrees.ordinary
#print axioms QuinticTrees.residual
#print axioms QuinticTrees.pencil
#print axioms QuinticTrees.roots
#print axioms QuinticTrees.surface
#print axioms QuinticTrees.netEquation
#print axioms QuinticTrees.rootExchange
#print axioms QuinticTrees.secondNet
#print axioms QuinticTrees.translate
#print axioms QuinticTrees.squares
#print axioms QuinticTrees.negativeNet
