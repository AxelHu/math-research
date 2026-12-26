import CutOverlaps
import Lean.Util.CollectAxioms
import Verified.Attractors
import Verified.Boundary
import Verified.Compatibility
import Verified.Conformal
import Verified.Domain
import Verified.Line
import Verified.Similarity

/-! Check all project declarations, including the portions of the eight
upstream libraries imported by CutOverlaps and the seven theorem sheets. -/
open Lean

run_cmd do
  let env ← getEnv
  let libraries := #[`AnalyticOverlaps, `CommonStates, `CutOverlaps, `DependentOverlaps, `DistinctPressure, `HolomorphicOverlaps, `MobiusOverlaps, `ProjectiveMultipliers, `RealMultipliers]
  let mut audit : CollectAxioms.State := {}
  let mut modules := 0
  let mut total := 0
  let mut proofs := 0
  let mut readers := 0
  let mut auxiliary := 0
  let mut auxiliaryProofs := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    let sheet := (`Verified).isPrefixOf mod
    unless sheet || libraries.any (fun m => m.isPrefixOf mod) do continue
    if sheet then readers := readers + 1 else modules := modules + 1
    for n in data.constNames do
      let some ci := env.checked.get.find? n | throwError "missing {n} in {mod}"
      if ci.isUnsafe then throwError "unsafe {n}"
      if sheet then auxiliary := auxiliary + 1 else total := total + 1
      match ci with
      | .axiomInfo _ => throwError "axiom {n}"
      | .thmInfo _ =>
        if sheet then auxiliaryProofs := auxiliaryProofs + 1 else proofs := proofs + 1
      | _ => pure ()
      let (_, state) := ((CollectAxioms.collect n).run env).run audit
      audit := state
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless modules == 3718 && total == 58999 && proofs == 38774 do
    throwError "unexpected counts {modules} / {total} / {proofs}"
  unless readers == 7 && auxiliary == 57 do
    throwError "unexpected sheet counts {readers} / {auxiliary}"
  logInfo m!"PROJECT_AUDIT_PASS {modules} modules / {total} declarations / {proofs} proof constants {audit.axioms}"
  logInfo m!"READERS_PASS {readers} sheets / {auxiliary} declarations / {auxiliaryProofs} proof constants"
