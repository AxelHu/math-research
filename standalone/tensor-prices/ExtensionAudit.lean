module

import all ChainComparison.Action
import all ChainComparison.Adapted
import all ChainComparison.Ambient
import all ChainComparison.Chain
import all ChainComparison.ChainAction
import all ChainComparison.Coordinates
import all ChainComparison.Criterion
import all ChainComparison.Cut
import all ChainComparison.Decomposition
import all ChainComparison.Digit
import all ChainComparison.Flags
import all ChainComparison.Layer
import all ChainComparison.LiftBasis
import all ChainComparison.Normal
import all ChainComparison.Preparation
import all ChainComparison.Representatives
import all ChainComparison.Ring
import all ChainComparison.Top
import all ChainComparison.Uniserial
import all ChainComparison
import all RankTransport.Active
import all RankTransport.Area
import all RankTransport.Attained
import all RankTransport.Binary
import all RankTransport.Budgets
import all RankTransport.Characteristic
import all RankTransport.Charge
import all RankTransport.Compact
import all RankTransport.Comparison
import all RankTransport.Cube
import all RankTransport.Deletion
import all RankTransport.Derivative
import all RankTransport.Dominance
import all RankTransport.Dual
import all RankTransport.Even
import all RankTransport.Excess
import all RankTransport.Extremum
import all RankTransport.Fair
import all RankTransport.Forest
import all RankTransport.Generating
import all RankTransport.Greedy
import all RankTransport.Independent
import all RankTransport.Integral
import all RankTransport.Laplace
import all RankTransport.Layers
import all RankTransport.LowLaw
import all RankTransport.Matching
import all RankTransport.Modes
import all RankTransport.Odd
import all RankTransport.OrbitLaw
import all RankTransport.OrbitLoss
import all RankTransport.Profile
import all RankTransport.Projection
import all RankTransport.Push
import all RankTransport.Radial
import all RankTransport.Readout
import all RankTransport.SignBasis
import all RankTransport.Tilt
import all RankTransport.Toggle
import all RankTransport.Unique
import all RankTransport.Upper
import all RankTransport
import all Splitting.BasisPair
import all Splitting.Cuts
import all Splitting.Defect
import all Splitting.Dual
import all Splitting.EntryLift
import all Splitting.Euler
import all Splitting.Exceptional
import all Splitting.Extend
import all Splitting.GradedHead
import all Splitting.HeadEquation
import all Splitting.InitialLift
import all Splitting.IntegralHead
import all Splitting.Intervals
import all Splitting.PairLift
import all Splitting.PartitionLift
import all Splitting.Sites
import all Splitting.Slice
import all Splitting.Socle
import all Splitting.Solve
import all Splitting.SplitIntertwiner
import all Splitting.Square
import all Splitting.Strings
import all Splitting.Transpose
import all Splitting.Weights
import all Splitting
import all SquareRepair.Affinity
import all SquareRepair.Assignment
import all SquareRepair.BlockedRank
import all SquareRepair.CoinTest
import all SquareRepair.Cube
import all SquareRepair.Experiment
import all SquareRepair.Minor
import all SquareRepair.Mixture
import all SquareRepair.Observation
import all SquareRepair.Period
import all SquareRepair.Pivot
import all SquareRepair.Schedule
import all SquareRepair.Slots
import all SquareRepair.Transport
import all SquareRepair
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-!
# Check all declarations in the declared libraries

The Lean 4.37 public axiom collector uses the per-module dependency
records from elaboration. The accompanying leanchecker invocation also
replays the modules. Neither check substitutes for reading the statements.
-/
open Lean

run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut count : Nat := 0
  let mut proofs : Nat := 0
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`SquareRepair).isPrefixOf mod || (`RankTransport).isPrefixOf mod || (`Splitting).isPrefixOf mod || (`ChainComparison).isPrefixOf mod then
      let mut n : Nat := 0
      let mut r : Nat := 0
      for name in data.constNames do
        let some ci := env.checked.get.find? name | throwError "missing {name}"
        if ci.isUnsafe then throwError "unsafe declaration {name}"
        if ci.isPartial then
          let .str parent "_unsafe_rec" := name | throwError "partial declaration {name}"
          let some (.defnInfo body) := env.checked.get.find? parent |
            throwError "missing definition for {name}"
          unless body.safety == .safe do throwError "non-total definition {parent}"
        else
          for dep in ci.getUsedConstantsAsSet do
            if let .str _ "_unsafe_rec" := dep then
              throwError "{name} uses a compiler implementation {dep}"
        match ci with
        | .axiomInfo _ => throwError "axiom {name}"
        | .thmInfo _ => r := r+1
        | _ => pure ()
        for ax in ← collectAxioms name do
          unless [`propext, `Classical.choice, `Quot.sound].contains ax do
            throwError "unexpected axiom {ax} in {name}"
          seen := seen.insert ax
        n := n+1
      logInfo m!"module: {mod} constants: {n} proof constants: {r}"
      modules := modules+1
      count := count+n
      proofs := proofs+r
  unless modules == 102 do throwError "unexpected module count {modules}"
  logInfo m!"AXIOM_AUDIT_PASS {modules} modules / {count} declarations / {proofs} proof constants, {seen.toList}"
