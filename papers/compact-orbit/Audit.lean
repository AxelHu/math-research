import CompactOrbit
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/compact-orbit/Audit.lean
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
    if (`CompactOrbit).isPrefixOf mod then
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
  unless m == 28 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, {audit.axioms}"

#print axioms CompactOrbit.le_hull
#print axioms CompactOrbit.stable_hull
#print axioms CompactOrbit.hull_le
#print axioms CompactOrbit.quotient_mono
#print axioms CompactOrbit.Profile.min_surplus
#print axioms CompactOrbit.OrbitBound.formula
#print axioms CompactOrbit.ComponentInf.attains
#print axioms CompactOrbit.replace_cost
#print axioms CompactOrbit.exact_formula
#print axioms CompactOrbit.finite_tests
#print axioms CompactOrbit.acceptance_iff
#print axioms CompactOrbit.Rates.reads
#print axioms CompactOrbit.Rates.exact
#print axioms CompactOrbit.Blocks.Geometry.missing
#print axioms CompactOrbit.Blocks.Missing.pool_decay
#print axioms CompactOrbit.Rates.uniform_positive
#print axioms CompactOrbit.strict_iff
#print axioms CompactOrbit.formula_gap_iff
#print axioms CompactOrbit.bernoulli_criterion
#print axioms CompactOrbit.Profile.open_strict
#print axioms CompactOrbit.Profile.compact_gap
#print axioms CompactOrbit.pullRow_orth
#print axioms CompactOrbit.pullRow_mul
#print axioms CompactOrbit.Blocks.prefix_match
#print axioms CompactOrbit.Blocks.suffix_entropy_le
#print axioms CompactOrbit.Blocks.mapMass_comp
#print axioms CompactOrbit.Blocks.prefix_entropy_le
#print axioms CompactOrbit.Blocks.transition_bound
#print axioms CompactOrbit.Blocks.orbit_communicates
#print axioms CompactOrbit.finite_orbit_rate
#print axioms CompactOrbit.Blocks.orbit_rate
#print axioms CompactOrbit.Blocks.finite_orbit_of_finiteIndex
#print axioms CompactOrbit.Blocks.canonicalRate_bot
#print axioms CompactOrbit.Blocks.rates_of_finiteIndex
#print axioms CompactOrbit.bernoulli_criterion_of_finiteIndex
#print axioms CompactOrbit.Blocks.orbit_of_generated
#print axioms CompactOrbit.Blocks.orbit_of_closure
#print axioms CompactOrbit.OrthogonalAction.pullRow_comap
#print axioms CompactOrbit.Blocks.Similarities.meanLoss_pos
#print axioms CompactOrbit.Blocks.Similarities.geometry
#print axioms CompactOrbit.Blocks.Similarities.rotated_limit
#print axioms CompactOrbit.Blocks.Similarities.raw_rates
#print axioms CompactOrbit.similarity_criterion
