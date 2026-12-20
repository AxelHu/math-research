import WeightedSpectrum
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/weighted-spectrum/Audit.lean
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
    if (`WeightedSpectrum).isPrefixOf mod then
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
  unless m == 95 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants; {audit.axioms}"

#print axioms WeightedSpectrum.Admissible.attain
#print axioms WeightedSpectrum.Admissible.continuous
#print axioms WeightedSpectrum.change_coefficient
#print axioms WeightedSpectrum.Observation.gain
#print axioms WeightedSpectrum.Replacement.per_slot
#print axioms WeightedSpectrum.no_repeated_replacement
#print axioms WeightedSpectrum.line_bound
#print axioms WeightedSpectrum.resolve
#print axioms WeightedSpectrum.normalized_mix
#print axioms WeightedSpectrum.extreme_max
#print axioms WeightedSpectrum.Rates.best_zero
#print axioms WeightedSpectrum.Rates.best_raw
#print axioms WeightedSpectrum.Rates.exclude_high
#print axioms WeightedSpectrum.Rates.pressure_limit
#print axioms WeightedSpectrum.Rates.saturated
#print axioms WeightedSpectrum.Rates.below_cap
#print axioms WeightedSpectrum.Rates.agree_near_one
#print axioms WeightedSpectrum.Rates.left_limit
#print axioms WeightedSpectrum.Affine.System.strong_attained
#print axioms WeightedSpectrum.Affine.System.strong_maximum
#print axioms WeightedSpectrum.Affine.System.unit_product_iff
#print axioms WeightedSpectrum.Affine.System.unit_limit
#print axioms WeightedSpectrum.Affine.Example.unit_symbols
#print axioms WeightedSpectrum.Affine.Example.unit_branches
#print axioms WeightedSpectrum.Affine.Example.unit_overlap
#print axioms WeightedSpectrum.Affine.Example.unit_map_mass
#print axioms WeightedSpectrum.Affine.Example.unit_counterexample
#print axioms WeightedSpectrum.Affine.Example.grid_strict
#print axioms WeightedSpectrum.Four.System.symbol_count
#print axioms WeightedSpectrum.Four.System.no_fixed_point
#print axioms WeightedSpectrum.Four.System.exact_overlap
#print axioms WeightedSpectrum.Four.System.analytic
#print axioms WeightedSpectrum.Four.System.rational
#print axioms WeightedSpectrum.Four.System.two_branches_cover
#print axioms WeightedSpectrum.Four.Example.distinct
#print axioms WeightedSpectrum.Four.Example.law_rational
#print axioms WeightedSpectrum.Four.Example.tilt_total
#print axioms WeightedSpectrum.Four.System.map_mass
#print axioms WeightedSpectrum.Four.System.mapProb_eq
#print axioms WeightedSpectrum.Four.System.exact_maximum
#print axioms WeightedSpectrum.Four.Example.every_stationary_gap
#print axioms WeightedSpectrum.Four.Example.grid_gap
#print axioms WeightedSpectrum.Four.Example.grid_liminf_gap
#print axioms WeightedSpectrum.Four.System.Stationary.converges
#print axioms WeightedSpectrum.Four.System.strict_test
#print axioms WeightedSpectrum.Four.System.tight_test
#print axioms WeightedSpectrum.Four.System.strict_multiples
#print axioms WeightedSpectrum.Four.Example.all_multiples
#print axioms WeightedSpectrum.Four.Example.infimum_lt
#print axioms WeightedSpectrum.Four.Example.two_limits_strict
