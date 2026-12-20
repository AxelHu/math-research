import PenultimateEven
import Lean.Util.CollectAxioms

/-! Standalone trust audit for the Lean companion to preprint 208. -/
open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut mods := 0
  let mut decls := 0
  let mut proofs := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`PenultimateEven).isPrefixOf mod then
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
  unless mods == 13 do throwError "unexpected module count: {mods}"
  logInfo m!"AXIOM_AUDIT_PASS {mods} modules / {decls} declarations / {proofs} proof constants {audit.axioms}"

#print axioms PenultimateEven.Four.choose
#print axioms PenultimateEven.Peak.three
#print axioms PenultimateEven.Peak.universal
#print axioms PenultimateEven.Four.star
#print axioms PenultimateEven.balance_four
#print axioms PenultimateEven.reduce_four
#print axioms PenultimateEven.saturation_or_star
#print axioms PenultimateEven.sum_orders
#print axioms PenultimateEven.OrderEquation.constant
#print axioms PenultimateEven.OrderEquation.triangle
#print axioms PenultimateEven.Window.adjust
#print axioms PenultimateEven.Window.exchange
#print axioms PenultimateEven.projection
#print axioms PenultimateEven.Four.two_blocks
#print axioms PenultimateEven.seed
#print axioms PenultimateEven.Seven.checked
#print axioms PenultimateEven.Seven.no_two_triangles
#print axioms PenultimateEven.Four.inconsistent
#print axioms PenultimateEven.single_line
#print axioms PenultimateEven.block_size
#print axioms PenultimateEven.CenterOrders.occupied
#print axioms PenultimateEven.CenterOrders.transport
#print axioms PenultimateEven.CenterOrders.from_swaps
#print axioms PenultimateEven.CenterOrders.potential
#print axioms PenultimateEven.CenterOrders.support
