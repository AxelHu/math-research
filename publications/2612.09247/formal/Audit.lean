import IsolatedClusters
import Lean.Util.CollectAxioms

/-!
Run outside the proof library. Audit every declaration, including
private helpers, in all three frozen libraries, three frozen readers
and the manuscript's additions. Only standard mathematical axioms are
permitted. Check the sole partial compiler implementation separately
and reject any reference to it in every other local type and value.
Both imports and kernel replay are checked by verify.py.
-/

open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let generated := `SparseMarkers.k._unsafe_rec
  let mut generatedCount := 0
  let mut modules := 0
  let mut total := 0
  let mut proofs := 0
  let mut added := 0
  let mut addedProofs := 0
  let mut addedModules := 0
  let prefixes : List Name :=
    [`Staircase, `PowerCrust, `SparseMarkers, `LowdimSources, `IsolatedClusters]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if prefixes.any (fun p => p.isPrefixOf mod) then
      let mut n := 0
      let mut t := 0
      for name in data.constNames do
        let some ci := env.checked.get.find? name | throwError "missing {name}"
        if ci.isUnsafe then throwError "unsafe declaration {name}"
        if ci.isPartial then
          unless name == generated do throwError "unexpected partial declaration {name}"
          generatedCount := generatedCount + 1
        else if ci.getUsedConstantsAsSet.contains generated then
          throwError "reference from {name} to the partial executable implementation"
        match ci with
        | .axiomInfo _ => throwError "local axiom {name}"
        | .thmInfo _ => t := t + 1
        | _ => pure ()
        let (_, st) := ((CollectAxioms.collect name).run env).run audit
        audit := st
        n := n + 1
      logInfo m!"{mod} {n} declarations / {t} proof constants"
      modules := modules + 1
      total := total + n
      proofs := proofs + t
      if (`IsolatedClusters).isPrefixOf mod then
        addedModules := addedModules + 1
        added := added + n
        addedProofs := addedProofs + t
  unless generatedCount == 1 do throwError "wrong count of compiler implementations"
  logInfo m!"PARTIAL_CHECK {generated} has no references from the other {total - 1} local declarations"
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "unexpected axiom {a}"
  unless modules == 57 && addedModules == 9 do
    throwError "unexpected module count {modules}, local {addedModules}"
  logInfo m!"ADDITIONS {addedModules} modules / {added} declarations / {addedProofs} proof constants"
  logInfo m!"AUDIT_PASS {modules} modules / {total} declarations / {proofs} proof constants"
  logInfo m!"axioms {audit.axioms}"

#print SparseMarkers.k
#print axioms SparseMarkers.k
#print axioms IsolatedClusters.Window.annulus
#print axioms IsolatedClusters.Windows.fail_uniform
#print axioms IsolatedClusters.Windows.lower_zero
#print axioms IsolatedClusters.quasi_zero_of_spectrum
#print axioms IsolatedClusters.Shelves.window
#print axioms IsolatedClusters.Shelves.windows
#print axioms IsolatedClusters.Shelves.spectrum_zero
#print axioms IsolatedClusters.Space.windows
#print axioms IsolatedClusters.Plane.low_predecessor
#print axioms IsolatedClusters.Plane.cubic_width
#print axioms IsolatedClusters.Plane.vertical_budget
#print axioms IsolatedClusters.Plane.limits
#print axioms IsolatedClusters.Plane.exponent_bounds
#print axioms IsolatedClusters.Plane.log_scale
#print axioms IsolatedClusters.Plane.misses_fixed_power
#print axioms IsolatedClusters.Plane.window
#print axioms IsolatedClusters.Plane.explicit_window
#print axioms IsolatedClusters.Plane.explicit_annuli
#print axioms IsolatedClusters.Plane.windows
#print axioms IsolatedClusters.Plane.alphabet
#print axioms IsolatedClusters.Plane.cubic_derivative
#print axioms IsolatedClusters.Plane.slope_lip
#print axioms IsolatedClusters.Plane.global_derivative
#print axioms IsolatedClusters.Plane.small_tail
#print axioms IsolatedClusters.Plane.irrational_parameter
#print axioms IsolatedClusters.Plane.inverseA
#print axioms IsolatedClusters.Plane.inverseB
#print axioms IsolatedClusters.Space.inverseF
#print axioms IsolatedClusters.Space.inverseG
#print axioms IsolatedClusters.finite_regularity
#print axioms IsolatedClusters.spatial
#print axioms IsolatedClusters.planar
#print axioms SmoothCounterexample.example_in_the_plane
#print axioms AnalyticCounterexample.three_space
#print axioms AnalyticPlane.two_space
