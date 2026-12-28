import CornerTheorem
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Independent audit of the application. Read all proof terms in the
application, restrict the dependency walk to this supplement and #162,
and report the actual constants reached by the final statements. -/

open Lean
run_cmd do
  let env ← getEnv
  let mut project : NameSet := {}
  let mut audit : CollectAxioms.State := {}
  let mut count := 0
  let mut decls := 0
  let mut modules := 0
  let targets : List Name := [
    `CornerLaw,
    `CornerDifference,
    `CornerRadial,
    `CornerPositive,
    `CornerSmall,
    `CornerGap,
    `CornerQuarter,
    `CornerCriterion,
    `CornerLevels,
    `CornerExact,
    `CornerHull,
    `CornerMass,
    `CornerUniform,
    `CornerPrice,
    `CornerCosts,
    `CornerSeparation,
    `CornerHoles,
    `CornerDensity,
    `CornerTangent,
    `CornerChart,
    `CornerNinth,
    `CornerSupport,
    `CornerSource,
    `CornerAngles,
    `CornerTheorem]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    let app := targets.contains mod
    if app then modules := modules + 1
    if app || (`MultiplicativeConvolutions).isPrefixOf mod then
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
    (`CornerProjection.Ratio.sharp_angles,
      [`CornerProjection.Ratio.charts_ae,
       `CornerProjection.Ratio.angular_zero,
       `CornerProjection.Ratio.sharp_slopes,
       `CornerProjection.Ratio.ninth,
       `CornerProjection.Ratio.intersections,
       `CornerProjection.Ratio.no_density,
       `CornerProjection.Ratio.hole_at,
       `CornerProjection.Ratio.injective_positive,
       `CornerProjection.Ratio.collisions_null,
       `CornerProjection.Ratio.collisions_positive,
       `CornerProjection.Ratio.slope_null_half,
       `CornerProjection.Ratio.information_and_atoms,
       `CornerProjection.Ratio.raw_eq,
       `MultiplicativeConvolutions.OriginalRadialDirection.slope_all],
      [`CornerProjection.Ratio.uniform_slopes, `CornerProjection.Ratio.radial]),
    (`CornerProjection.Ratio.ninth,
      [`CornerProjection.Ratio.thin_price,
       `CornerProjection.Ratio.patch_ribbon,
       `CornerProjection.Ratio.tangent_ae,
       `CornerProjection.Ratio.spaced_of_tangent,
       `CornerProjection.Ratio.embedded_origin,
       `CornerProjection.Ratio.almost_no_spacing,
       `CornerProjection.Tent.separation],
      [`CornerProjection.Ratio.slope_ac, `CornerProjection.Ratio.intersections, `CornerProjection.Ratio.radial]),
    (`CornerProjection.Ratio.intersections,
      [`CornerProjection.Ratio.image_price,
       `CornerProjection.Ratio.price_level,
       `CornerProjection.Ratio.spaced_of_positive,
       `CornerProjection.Ratio.no_density,
       `CornerProjection.Tent.separation],
      [`CornerProjection.Ratio.ninth, `CornerProjection.Ratio.slope_ac]),
    (`CornerProjection.Ratio.radial,
      [`MultiplicativeConvolutions.OriginalRadialDirection.every_center_surface,
       `MultiplicativeConvolutions.OriginalRadialDirection.slope_all,
       `CornerProjection.Ratio.information_and_atoms],
      [`CornerProjection.Ratio.ninth]),
    (`CornerProjection.Ratio.mixed_angles,
      [`CornerProjection.Ratio.positive_interval,
       `CornerProjection.Ratio.collisions_positive,
       `CornerProjection.Ratio.sharp_angles],
      []),
    (`CornerProjection.Ratio.local_zero,
      [`CornerProjection.Ratio.local_collisions,
       `CornerProjection.Ratio.positive_ball,
       `CornerProjection.Ratio.slope_ac,
       `CornerProjection.Ratio.intersections],
      [`CornerProjection.Ratio.ninth]),
    (`CornerProjection.Ratio.last_angle,
      [`CornerProjection.Ratio.every_slope_at_quarter,
       `CornerProjection.Ratio.intersections,
       `CornerProjection.Ratio.angular_zero],
      [`CornerProjection.Ratio.ninth, `CornerProjection.Ratio.slope_ac]),
    (`CornerProjection.Ratio.uniform_ninth,
      [`CornerProjection.Ratio.uniform_slopes,
       `CornerProjection.Ratio.finite_root,
       `CornerProjection.Ratio.overlap_root,
       `CornerProjection.Ratio.exact_zero,
       `CornerProjection.Ratio.hulls_positive,
       `CornerProjection.Ratio.double_mass,
       `CornerProjection.Ratio.spacing,
       `CornerProjection.positive_of_frostman],
      [`CornerProjection.Ratio.ninth, `CornerProjection.Ratio.intersections, `CornerProjection.Ratio.slope_ac]),
    (`CornerProjection.Ratio.touching,
      [`CornerProjection.Ratio.contact,
       `CornerProjection.Ratio.contact_positive,
       `CornerProjection.Ratio.hulls_positive],
      [`CornerProjection.Ratio.ninth, `CornerProjection.Ratio.intersections]),
    (`CornerProjection.Ratio.source_dimension,
      [`CornerProjection.Ratio.square_size,
       `CornerProjection.Ratio.source_positive,
       `CornerProjection.Ratio.source_upper,
       `CornerProjection.Ratio.contact_positive],
      [`CornerProjection.Ratio.ninth, `CornerProjection.Ratio.intersections])]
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

#check CornerProjection.Ratio.source_dimension
#check CornerProjection.Ratio.collision_length
#check CornerProjection.Ratio.exceptional
#check CornerProjection.Ratio.sharp_angles
#check CornerProjection.Ratio.sharp_slopes
#check CornerProjection.Ratio.local_zero
#check CornerProjection.Ratio.mixed_angles
#check CornerProjection.Ratio.last_angle
#check CornerProjection.Ratio.touching
#check CornerProjection.Ratio.uniform_slopes
#check CornerProjection.Ratio.uniform_ninth
#check CornerProjection.Ratio.radial
#print axioms CornerProjection.Ratio.sharp_angles
#print axioms CornerProjection.Ratio.uniform_ninth
