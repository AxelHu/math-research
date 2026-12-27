import IsolatedClusters

/-!
Separate local proof dependencies from module imports. Follow references in the
types and values of the selected declarations, stopping at the upstream
boundary (Lean, Mathlib, and their packages). Also check the modules that are
deliberately imported for comparison but have no role in the new proofs.
-/

open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut owners : Std.HashMap Name Name := {}
  let origins : List Name :=
    [`Staircase, `PowerCrust, `SparseMarkers, `LowdimSources, `IsolatedClusters]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if origins.any (fun p => p.isPrefixOf mod) then
      for n in data.constNames do
        owners := owners.insert n mod
  let tests : List (Name × List Name) :=
    [(`IsolatedClusters.finite_regularity, [`Staircase]),
     (`IsolatedClusters.spatial, [`PowerCrust]),
     (`IsolatedClusters.planar, [`SparseMarkers, `PowerCrust.Maps3]),
     (`IsolatedClusters.Plane.explicit_annuli, [`SparseMarkers]),
     (`IsolatedClusters.Plane.misses_fixed_power, [`SparseMarkers]),
     (`IsolatedClusters.Windows.lower_zero, []),
     (`IsolatedClusters.Windows.fail_uniform, [])]
  for (root, allowed) in tests do
    let mut pending := [root]
    let mut seen : NameSet := ∅
    let mut used : NameSet := ∅
    while !pending.isEmpty do
      let n := pending.head!
      pending := pending.tail
      unless seen.contains n do
        let some mod := owners[n]? | throwError "missing owner for {n}"
        if mod == `Staircase.CriticalEstimates ||
            !((`IsolatedClusters).isPrefixOf mod || allowed.any (fun p => p.isPrefixOf mod)) then
          throwError "unexpected dependency while checking {root}: {mod}, {n}"
        let some ci := env.checked.get.find? n | throwError "missing {n}"
        seen := seen.insert n
        used := used.insert mod
        for target in ci.getUsedConstantsAsSet do
          if owners.contains target && !seen.contains target then
            pending := target :: pending
    for prefixName in allowed do
      unless used.toList.any (fun m => prefixName.isPrefixOf m) do
        throwError "missing expected library {prefixName} for {root}"
    logInfo m!"{root} / {seen.toList.length} local constants / {used.toList.length} modules"
    for mod in used do
      logInfo m!"  {mod}"
    if root == `IsolatedClusters.planar then
      for n in seen do
        if owners[n]? == some `PowerCrust.Maps3 then
          logInfo m!"    scalar dependency: {n}"
  logInfo "DEPENDENCY_CHECK_PASS"
