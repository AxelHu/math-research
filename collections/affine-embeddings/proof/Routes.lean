import Bridge
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-!
This is an audit, not an import of any proof. Traverse project constants
in declaration types and bodies. Check the two routes for strong separation.
-/
open Lean

run_cmd do
  let env ← getEnv
  let mut project : NameSet := {}
  let mut count := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if [`AdditiveGrowth, `AffineEmbeddings, `WeakEmbeddings, `Bridge].any
        (fun root => root.isPrefixOf mod) then
      for n in data.constNames do
        project := project.insert n
        if mod == `Bridge then
          let some info := env.find? n | throwError "missing {n}"
          if info.isUnsafe then throwError "unsafe {n}"
          match info with
          | .axiomInfo _ => throwError "local axiom {n}"
          | .thmInfo _ => count := count + 1
          | _ => pure ()
  if count < 3 then throwError "missing bridge proofs"
  let routes : List (Name × List Name × List Name) := [
    (`SegmentCriterion.strong_from_weak,
      [`SegmentCriterion.clusters_of_strong, `SegmentCriterion.no_segment_of_strong,
       `WeakEmbeddings.affine_image, `WeakEmbeddings.log_cone],
      [`AffineEmbeddings.affine_image, `AffineEmbeddings.log_cone]),
    (`WeakEmbeddings.affine_image,
      [`WeakEmbeddings.binary, `WeakEmbeddings.World.no_growth, `WeakEmbeddings.World.improve,
       `WeakEmbeddings.World.Growth.select, `WeakEmbeddings.World.Book.harvest,
       `WeakEmbeddings.World.Book.sweep, `WeakEmbeddings.World.Book.joint,
       `WeakEmbeddings.World.bad_rare, `AffineEmbeddings.no_invariant_flat,
       `AffineEmbeddings.binary_block, `AffineEmbeddings.RationalCone.direction,
       `WeakEmbeddings.Clusters.avoids, `AdditiveGrowth.uniform_many],
      [`AffineEmbeddings.binary, `AffineEmbeddings.affine_image]),
    (`WeakEmbeddings.noSegment_iff_binary,
      [`WeakEmbeddings.affine_image, `WeakEmbeddings.segment_obstruction],
      [`AffineEmbeddings.affine_image]),
    (`AffineEmbeddings.affine_image,
      [`AffineEmbeddings.binary, `AffineEmbeddings.binary_block, `AdditiveGrowth.uniform_many],
      [`WeakEmbeddings.affine_image])]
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
  logInfo m!"PASS {count} bridge proofs. All four routes checked."

#check SegmentCriterion.strong_from_weak
#check WeakEmbeddings.noSegment_iff_binary
#check WeakEmbeddings.affine_image
#check WeakEmbeddings.log_cone
#check WeakEmbeddings.segment_obstruction
#check WeakEmbeddings.WeakSeparation.clusters
#check WeakEmbeddings.OpenCondition.clusters
#check WeakEmbeddings.Clusters.avoids
#check WeakEmbeddings.World.Growth.select
#check WeakEmbeddings.World.improve
#check AdditiveGrowth.uniform_many
#print axioms SegmentCriterion.strong_from_weak
