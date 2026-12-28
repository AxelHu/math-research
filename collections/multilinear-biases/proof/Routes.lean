import VaryingBalance
import RepeatRigidity
import BiasSpectrum
import PrimitiveInverse
import BiasRigidity
import PolynomialSpectrum
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Check the new modules and inspect the project declarations used in their proofs. -/

open Lean
run_cmd do
  let env ← getEnv
  let mut project : NameSet := {}
  let mut audit : CollectAxioms.State := {}
  let mut count := 0
  let mut decls := 0
  let mut modules := 0
  let targets : List Name := [`LawComparison, `Balance, `VaryingBalance, `RepeatRigidity]
  let upstream : List Name := [`BiasSpectrum, `PrimitiveInverse, `BiasRigidity, `PolynomialSpectrum]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    let app := targets.contains mod
    if app then modules := modules + 1
    if app || upstream.any (fun r => r.isPrefixOf mod) then
      for n in data.constNames do
        project := project.insert n
        if app then
          let some info := env.checked.get.find? n | throwError "missing {n}"
          if info.isUnsafe then throwError "unsafe {n}"
          match info with
          | .axiomInfo _ => throwError "local axiom {n}"
          | .thmInfo _ => count := count + 1
          | _ => pure ()
          let (_, st) := ((CollectAxioms.collect n).run env).run audit
          audit := st
          decls := decls + 1
  unless modules == targets.length do throwError "incomplete module set {modules}"
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  logInfo m!"AUDIT_PASS {modules} modules / {decls} constants / {count} proof constants / {audit.axioms}"
  let routes : List (Name × List Name × List Name) := [
    (`PrimitiveInverse.inverse,
      [`PrimitiveInverse.vanishing, `PrimitiveInverse.bounded],
      []),
    (`PrimitiveInverse.eberhard,
      [`PrimitiveInverse.inverse, `BiasSpectrum.eberhard_problem_4_3, `BiasSpectrum.bias_spectrum],
      []),
    (`PrimitiveInverse.distribution_space,
      [`PrimitiveInverse.inverse, `BiasSpectrum.laws_iff_center],
      []),
    (`PrimitiveInverse.stabilizers,
      [`PrimitiveInverse.inverse, `BiasSpectrum.stabilizer_formula],
      []),
    (`PrimitiveInverse.last_law,
      [`PrimitiveInverse.inverse, `BiasSpectrum.laws_last],
      []),
    (`PrimitiveInverse.last_moment,
      [`PrimitiveInverse.inverse, `BiasSpectrum.moment_last],
      []),
    (`BiasRigidity.phase_rigidity,
      [`PrimitiveInverse.inverse, `BiasRigidity.reduce_phase],
      []),
    (`BiasRigidity.vector_rigidity,
      [`PrimitiveInverse.inverse, `BiasRigidity.phase_rigidity],
      []),
    (`PolynomialSpectrum.attained,
      [`PolynomialSpectrum.all_inputs, `PolynomialSpectrum.strong],
      [`PrimitiveInverse.inverse]),
    (`PolynomialSpectrum.cloud_last,
      [`PrimitiveInverse.inverse, `PolynomialSpectrum.include_laws, `BiasSpectrum.laws_last, `PolynomialSpectrum.stabilizer_upper],
      []),
    (`PolynomialSpectrum.system_spectrum,
      [`PolynomialSpectrum.mass_attained, `PolynomialSpectrum.exponent, `PolynomialSpectrum.fixed_mass_last, `PrimitiveInverse.inverse],
      []),
    (`LawComparison.finite_model,
      [`PolynomialSpectrum.include_laws, `PolynomialSpectrum.attained],
      [`PrimitiveInverse.inverse]),
    (`LawComparison.whole_blocks,
      [`PolynomialSpectrum.stabilizer_upper, `PrimitiveInverse.stabilizers, `LawComparison.finite_model],
      []),
    (`LawComparison.values_compact,
      [`PolynomialSpectrum.attained, `LawComparison.mixed_law, `LawComparison.sample_fourier],
      []),
    (`LawComparison.values_last,
      [`LawComparison.mixed_last, `LawComparison.mixed_law, `PrimitiveInverse.last_moment, `PolynomialSpectrum.cloud_last, `PolynomialSpectrum.attained],
      []),
    (`LawComparison.varying_last,
      [`PolynomialSpectrum.zeros_last, `LawComparison.values_last, `LawComparison.poly_sum, `LawComparison.uniform_sample],
      []),
    (`LawComparison.not_closed,
      [`LawComparison.varying_last, `LawComparison.diagonal_pos],
      []),
    (`LawComparison.repeat_rigidity,
      [`LawComparison.copies_balanced, `LawComparison.mixed_law, `LawComparison.index_copies, `LawComparison.kernel_copies, `BiasRigidity.vector_rigidity, `PrimitiveInverse.inverse],
      [])]
  for (goal, required, excluded) in routes do
    let mut seen : NameSet := {}
    let mut stack := [goal]
    while !stack.isEmpty do
      let some n := stack.head? | throwError "empty stack"
      stack := stack.drop 1
      if seen.contains n then continue
      seen := seen.insert n
      let some c := env.find? n | throwError "unknown constant {n}"
      for dep in c.getUsedConstantsAsSet do
        if project.contains dep && !seen.contains dep then
          stack := dep :: stack
    for n in required do
      unless seen.contains n do throwError "{goal} misses {n}"
    for n in excluded do
      unless project.contains n do throwError "unknown exclusion {n}"
      if seen.contains n then throwError "{goal} uses {n}"
    logInfo m!"ROUTE_PASS {goal} includes {required} excludes {excluded}"
  logInfo m!"PASS {routes.length} routes checked."

#check LawComparison.finite_model
#check LawComparison.whole_blocks
#check LawComparison.mixed_eq
#check LawComparison.mixed_law
#check LawComparison.values_eq
#check LawComparison.values_compact
#check LawComparison.values_last
#check LawComparison.varying_sub
#check LawComparison.varying_last
#check LawComparison.diagonal_pos
#check LawComparison.not_closed
#check LawComparison.kernel_copies
#check LawComparison.index_copies
#check LawComparison.repeat_rigidity
