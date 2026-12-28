import SingletonTransfer
import LinkSharp
import ToleranceTrees
import LerayColours
import TolerancePairs
import ToleranceClocks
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
  let targets : List Name := [`SingletonClock, `GraphBound, `SingletonTransfer, `IncidenceBridge, `OneBudget, `ExtremalGrid, `Permission, `Price, `Profile, `ProfileSharp, `LinkSharp]
  let upstream : List Name := [`ToleranceTrees, `LerayColours, `TolerancePairs, `ToleranceClocks]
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
    (`ToleranceBundle.one_clock,
      [`ToleranceBundle.stitch, `ToleranceBundle.last_box, `ToleranceClocks.build],
      [`ToleranceTrees.one_tolerance]),
    (`ToleranceBundle.eta_graph,
      [`ToleranceBundle.merge_hits, `ToleranceBundle.cover_bounds, `ToleranceTrees.sharp, `ToleranceBundle.one_clock, `ToleranceClocks.full_collapse],
      []),
    (`ToleranceBundle.collapse_one,
      [`ToleranceBundle.eta_graph, `ToleranceClocks.collapse, `ToleranceClocks.weighted_transfer, `ToleranceBundle.one_clock],
      [`ToleranceTrees.one_tolerance]),
    (`ToleranceBundle.colourful_one,
      [`ToleranceClocks.colour, `ToleranceBundle.weighted_one],
      []),
    (`ToleranceBundle.both_at_two,
      [`TolerancePairs.pairs, `ToleranceBundle.collapse_leray, `LerayColours.principal_reg, `LerayColours.restricted, `ToleranceBundle.same_allowed, `LerayColours.marked_van],
      []),
    (`ToleranceBundle.both_sharp,
      [`ToleranceBundle.same_boundary, `TolerancePairs.sharp_restricted, `LerayColours.boundary_class],
      []),
    (`ToleranceBundle.weighted_two,
      [`ToleranceBundle.budget_one, `ToleranceBundle.ignore_collapse, `TolerancePairs.pairs],
      [`ToleranceBundle.ignore_leray]),
    (`ToleranceBundle.weighted_leray,
      [`ToleranceBundle.budget_one, `ToleranceBundle.ignore_leray, `LerayColours.restricted],
      [`ToleranceBundle.ignore_collapse, `TolerancePairs.pairs]),
    (`ToleranceBundle.Permission.restricted,
      [`ToleranceBundle.Permission.Final.price, `ToleranceBundle.Permission.chooseMarks, `ToleranceBundle.Permission.interval, `ToleranceBundle.Permission.Final.faces, `ToleranceClocks.build],
      [`ToleranceClocks.transfer]),
    (`ToleranceBundle.weighted_profile,
      [`ToleranceBundle.ignore_clock, `ToleranceBundle.profile_clock, `ToleranceBundle.profile_max, `ToleranceBundle.Permission.restricted, `ToleranceBundle.budget_one],
      [`LerayColours.restricted]),
    (`ToleranceBundle.weighted_profile_leray,
      [`ToleranceBundle.profile_leray, `ToleranceBundle.ignore_leray, `ToleranceBundle.profile_max, `LerayColours.restricted, `ToleranceBundle.budget_one],
      [`ToleranceBundle.Permission.restricted]),
    (`ToleranceBundle.restricted_colour,
      [`ToleranceBundle.profile_clock, `ToleranceClocks.colour],
      []),
    (`ToleranceBundle.Grid.sharp_profile,
      [`ToleranceBundle.Grid.core, `ToleranceBundle.Grid.realizes, `ToleranceBundle.Grid.necessary, `ToleranceBundle.Grid.sufficient, `ToleranceBundle.Grid.old_boundary, `ToleranceBundle.Grid.obstruction, `LerayColours.top_class, `ToleranceClocks.convex_clock, `LerayColours.Example.centre, `ToleranceBundle.profile_clock, `ToleranceBundle.collapse_leray],
      []),
    (`ToleranceBundle.Blocks.simultaneous,
      [`LerayColours.Links.question, `LerayColours.marked_van, `ToleranceBundle.Grid.obstruction],
      []),
    (`ToleranceBundle.Blocks.sharp_link,
      [`ToleranceBundle.Blocks.links, `ToleranceBundle.Blocks.step, `LerayColours.Toggle.van, `LerayColours.Van.right, `LerayColours.top_class, `LerayColours.Example.example_reg],
      [`LerayColours.Links.question])]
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

#check ToleranceBundle.one_clock
#check ToleranceBundle.eta_graph
#check ToleranceBundle.weighted_one
#check ToleranceBundle.collapse_one
#check ToleranceBundle.unit_one
#check ToleranceBundle.colourful_one
#check ToleranceBundle.collapse_leray
#check ToleranceBundle.same_allowed
#check ToleranceBundle.same_one
#check ToleranceBundle.leray_allowed
#check ToleranceBundle.both_at_two
#check ToleranceBundle.both_sharp
#check ToleranceBundle.ignore_collapse
#check ToleranceBundle.ignore_leray
#check ToleranceBundle.budget_one
#check ToleranceBundle.weighted_two
#check ToleranceBundle.weighted_leray
#check ToleranceBundle.Permission.restricted
#check ToleranceBundle.profile_max
#check ToleranceBundle.profile_clock
#check ToleranceBundle.profile_leray
#check ToleranceBundle.weighted_profile
#check ToleranceBundle.weighted_profile_leray
#check ToleranceBundle.restricted_colour
#check ToleranceBundle.Grid.realizes
#check ToleranceBundle.Grid.dimension
#check ToleranceBundle.Grid.sharp_centres
#check ToleranceBundle.Grid.sharp_all
#check ToleranceBundle.Grid.sharp_profile
#check ToleranceBundle.Blocks.simultaneous
#check ToleranceBundle.Blocks.sharp_link
