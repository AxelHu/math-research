import PrimeFermat
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/prime-fermat/Audit.lean
Only PrimeFermat and its submodules are local in this closure.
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
    if (`PrimeFermat).isPrefixOf mod then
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
      if (`PrimeFermat).isPrefixOf mod then
        own := own+n
        ownTs := ownTs+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 1 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, paper {own} declarations / {ownTs} proof constants; {audit.axioms}"

#print axioms PrimeFermat.spike_size
#print axioms PrimeFermat.no_spike
#print axioms PrimeFermat.prime_degree
#print axioms PrimeFermat.ordinary_one
#print axioms PrimeFermat.prime_square
#print axioms PrimeFermat.pencil_bound
#print axioms PrimeFermat.slope_congruence
#print axioms PrimeFermat.slope_eq
#print axioms PrimeFermat.degree
#print axioms PrimeFermat.expand_square
#print axioms PrimeFermat.contact_rigidity
#print axioms PrimeFermat.conic_section
#print axioms PrimeFermat.pair
#print axioms PrimeFermat.square_completion
#print axioms PrimeFermat.residual
#print axioms PrimeFermat.fixed_line_bound
#print axioms PrimeFermat.norm_budget
#print axioms PrimeFermat.band_index
#print axioms PrimeFermat.row_equality
#print axioms PrimeFermat.unit_spike
#print axioms PrimeFermat.endpoint
#print axioms PrimeFermat.determinant_cutoff
#print axioms PrimeFermat.parallel
#print axioms PrimeFermat.sharp_rows
#print axioms PrimeFermat.equality_identity
#print axioms PrimeFermat.equality_budget
