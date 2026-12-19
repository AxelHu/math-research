import QuadraticRank
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/quadratic-rank/Audit.lean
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
    if (`QuadraticRank).isPrefixOf mod then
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
  unless m == 19 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants; {audit.axioms}"

#print axioms QuadraticRank.Pencil.relation
#print axioms QuadraticRank.Pencil.vanish
#print axioms QuadraticRank.Pencil.finite_test
#print axioms QuadraticRank.Pencil.of_invariant
#print axioms QuadraticRank.Pencil.of_powers
#print axioms QuadraticRank.Pencil.test_iff
#print axioms QuadraticRank.Pencil.sharp
#print axioms QuadraticRank.Pencil.schur
#print axioms QuadraticRank.Pencil.homogeneous_schur
#print axioms QuadraticRank.Pencil.determined
#print axioms QuadraticRank.Incidence.strict_gap
#print axioms QuadraticRank.Incidence.two_maps
#print axioms QuadraticRank.Incidence.many_maps
#print axioms QuadraticRank.Count.comparison
#print axioms QuadraticRank.Count.square
#print axioms QuadraticRank.Count.step
#print axioms QuadraticRank.Count.narrow
#print axioms QuadraticRank.Count.wide
#print axioms QuadraticRank.Count.normalized_bound
#print axioms QuadraticRank.Count.estimate
#print axioms QuadraticRank.Source.grow
#print axioms QuadraticRank.Source.profile
#print axioms QuadraticRank.Profile.reduced_minimum
#print axioms QuadraticRank.Example.actual_counts
#print axioms QuadraticRank.Example.first_budget
#print axioms QuadraticRank.Example.costs
#print axioms QuadraticRank.Example.minima
