import EvenCotangentTop
import Lean.Util.CollectAxioms

/-! Standalone trust audit for the Lean companion to preprint 204. -/
open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut mods := 0
  let mut decls := 0
  let mut proofs := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`EvenCotangentTop).isPrefixOf mod then
      let mut n := 0
      let mut t := 0
      for name in data.constNames do
        let some ci := env.checked.get.find? name | throwError "missing {name}"
        if ci.isUnsafe then throwError "unsafe {name}"
        match ci with
        | .axiomInfo _ => throwError "axiom {name}"
        | .thmInfo _ => t := t + 1
        | _ => pure ()
        let (_, st) := ((CollectAxioms.collect name).run env).run audit
        audit := st
        n := n + 1
      logInfo m!"module: {mod} constants: {n} proof constants: {t}"
      mods := mods + 1
      decls := decls + n
      proofs := proofs + t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless mods == 20 do throwError "unexpected module count: {mods}"
  logInfo m!"AXIOM_AUDIT_PASS {mods} modules / {decls} declarations / {proofs} proof constants {audit.axioms}"

#print axioms EvenCotangentTop.Residual.transfer
#print axioms EvenCotangentTop.Hub.thirdEmpty
#print axioms EvenCotangentTop.Residual.classify
#print axioms EvenCotangentTop.Optimal.excludesTwin
#print axioms EvenCotangentTop.joint
#print axioms EvenCotangentTop.Eight.number
#print axioms EvenCotangentTop.Paths.validA
#print axioms EvenCotangentTop.Paths.validB
#print axioms EvenCotangentTop.Paths.same
#print axioms EvenCotangentTop.Paths.ratios
#print axioms EvenCotangentTop.Paths.different
#print axioms EvenCotangentTop.Paths.LinearValues.transport
#print axioms EvenCotangentTop.Paths.LinearValues.vanish
#print axioms EvenCotangentTop.Supported.admit
#print axioms EvenCotangentTop.double_line
#print axioms EvenCotangentTop.PairFound.blocks
#print axioms EvenCotangentTop.Seven.substitution_checked
#print axioms EvenCotangentTop.Seven.final_checked
#print axioms EvenCotangentTop.Seven.row_entry
#print axioms EvenCotangentTop.Seven.digit_packed
#print axioms EvenCotangentTop.Seven.factor
#print axioms EvenCotangentTop.Seven.seven_determinant
#print axioms EvenCotangentTop.Seven.lift_minor
#print axioms EvenCotangentTop.Seven.nullity_fifteen
