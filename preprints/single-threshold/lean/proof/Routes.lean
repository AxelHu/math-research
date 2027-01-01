import Lean.Util.CollectAxioms
import BarrierKernel
import PoissonSeries
import BarrierExponential
import CorrectedWalk
import VarianceClock
import ProjectiveLift
import MomentCorrections
import BarrierPotential
import BlockVariance
import StartingHeight
import Occupation
import SurvivalPotential
import SurvivalEstimate
import PrefixCover
import MutualCover
import SingularTransport
import LetterWalk
import LetterImages
import AffineSingular
import ProjectedFamily
import ProjectedSingular
import ProjectionDecay
import IndependentLetter
import CodedStationary
import CodedSeries
import AffineSeries
import ProjectedSeries
import CouplingDecay
import CouplingLimit
import CouplingPoisson
import CriticalRate
import MomentContinuity
import Annulus
import MinimumSequence
import ZeroOrbit
import FiniteArrangement
import OrbitAvoidance
import AffineLevels
import RankOneLimit
import NoAnnulus
import GeometricVariance
import IrreducibleProjection
import RowWalk.Compound
import RowWalk.Frames
import RowWalk.Angles
import RowWalk.Average
import RowWalk.Tests
import RowWalk.Coupling
import RowWalk.Loss
import RowWalk.Heights
import RowWalk.Directions
import RowWalk.Transpose
import RowWalk.ProjectionLaw
import Escape.Stationary
import Escape.Thin
import Escape.Harmonic
import Escape.Height
import Escape.Remaining
import Escape.Conditioning
import Escape.Menu
import Escape.Criterion
import Escape.Recurrence
import Escape.Eigenline
import Escape.Projections
import Escape.PathLaw
import Heights.Potential
import Heights.Transfer
import Heights.Laws
import Heights.Cover
import Heights.Comparison
import Heights.Addresses
import Heights.Energy
import Heights.Clock
import Heights.Rows
import Heights.Positions
import Heights.Application
import Slices.Coding
import Slices.Prefixes
import Slices.Translations
import Slices.Pairs
import Slices.Balls
import Slices.Differentiation
import Slices.Estimate
import Slices.Parameters
import Slices.Layers
import Slices.Application
import Recovery.Profile
import Recovery.Truncate
import Recovery.Logarithmic
import Recovery.Powers
import Recovery.Increment
import Recovery.Summation
import Recovery.Integrability
import Recovery.Fractional
import Recovery.Tests
import Recovery.Weak
import Recovery.Application
import BranchLaw.Potential
import BranchLaw.Heights
import BranchLaw.Density
import BranchLaw.Balance
import BranchLaw.Model
import BranchLaw.Words
import BranchLaw.Profiles
import BranchLaw.Proportion
import BranchLaw.Cylinders
import BranchLaw.Lengths
import BranchLaw.Line
import BranchLaw.Application
import Interaction.Mixed
import Interaction.Change
import Interaction.Loss
import Interaction.Transfer
import Interaction.Branches
import Interaction.Average
import Interaction.Rates
import Interaction.Correction
import Interaction.Bounds
import Interaction.Tail
import Interaction.Modulation
import Interaction.Moments
import Interaction.Maximal
import Interaction.Continuity
import Interaction.Application
import LatticeRead.Twice
import LatticeRead.Scalar
import LatticeRead.Monotone
import LatticeRead.Secants
import LatticeRead.Derivatives
import LatticeRead.Threshold
import LatticeRead.Transfer
import LatticeRead.Clock
import LatticeRead.Space
import LatticeRead.Profile
import LatticeRead.Tests
import LatticeRead.Response
import LatticeRead.Recursion
import LatticeRead.Contraction
import LatticeRead.Weak
import LatticeRead.Bernoulli
import LatticeRead.Expectation
import LatticeRead.Grid
import LatticeRead.Application

import RPPeak
import RPWeight
import RPProfile
import RPJumps
import RPCost
import RPSteps
import RPSpace
import RPReading
import RPSecant
import RPPacking
import RPMatrix

open Lean

/- Walk the constants of every module in this independent build.
Counts include internally generated proof constants. -/
run_cmd do
  let env ← getEnv
  let targets : List Name := [
    `BarrierKernel,
    `PoissonSeries,
    `BarrierExponential,
    `CorrectedWalk,
    `VarianceClock,
    `ProjectiveLift,
    `MomentCorrections,
    `BarrierPotential,
    `BlockVariance,
    `StartingHeight,
    `Occupation,
    `SurvivalPotential,
    `SurvivalEstimate,
    `PrefixCover,
    `MutualCover,
    `SingularTransport,
    `LetterWalk,
    `LetterImages,
    `AffineSingular,
    `ProjectedFamily,
    `ProjectedSingular,
    `ProjectionDecay,
    `IndependentLetter,
    `CodedStationary,
    `CodedSeries,
    `AffineSeries,
    `ProjectedSeries,
    `CouplingDecay,
    `CouplingLimit,
    `CouplingPoisson,
    `CriticalRate,
    `MomentContinuity,
    `Annulus,
    `MinimumSequence,
    `ZeroOrbit,
    `FiniteArrangement,
    `OrbitAvoidance,
    `AffineLevels,
    `RankOneLimit,
    `NoAnnulus,
    `GeometricVariance,
    `IrreducibleProjection,
    `RowWalk.Compound,
    `RowWalk.Frames,
    `RowWalk.Angles,
    `RowWalk.Average,
    `RowWalk.Tests,
    `RowWalk.Coupling,
    `RowWalk.Loss,
    `RowWalk.Heights,
    `RowWalk.Directions,
    `RowWalk.Transpose,
    `RowWalk.ProjectionLaw,
    `Escape.Stationary,
    `Escape.Thin,
    `Escape.Harmonic,
    `Escape.Height,
    `Escape.Remaining,
    `Escape.Conditioning,
    `Escape.Menu,
    `Escape.Criterion,
    `Escape.Recurrence,
    `Escape.Eigenline,
    `Escape.Projections,
    `Escape.PathLaw,
    `Heights.Potential,
    `Heights.Transfer,
    `Heights.Laws,
    `Heights.Cover,
    `Heights.Comparison,
    `Heights.Addresses,
    `Heights.Energy,
    `Heights.Clock,
    `Heights.Rows,
    `Heights.Positions,
    `Heights.Application,
    `Slices.Coding,
    `Slices.Prefixes,
    `Slices.Translations,
    `Slices.Pairs,
    `Slices.Balls,
    `Slices.Differentiation,
    `Slices.Estimate,
    `Slices.Parameters,
    `Slices.Layers,
    `Slices.Application,
    `Recovery.Profile,
    `Recovery.Truncate,
    `Recovery.Logarithmic,
    `Recovery.Powers,
    `Recovery.Increment,
    `Recovery.Summation,
    `Recovery.Integrability,
    `Recovery.Fractional,
    `Recovery.Tests,
    `Recovery.Weak,
    `Recovery.Application,
    `BranchLaw.Potential,
    `BranchLaw.Heights,
    `BranchLaw.Density,
    `BranchLaw.Balance,
    `BranchLaw.Model,
    `BranchLaw.Words,
    `BranchLaw.Profiles,
    `BranchLaw.Proportion,
    `BranchLaw.Cylinders,
    `BranchLaw.Lengths,
    `BranchLaw.Line,
    `BranchLaw.Application,
    `Interaction.Mixed,
    `Interaction.Change,
    `Interaction.Loss,
    `Interaction.Transfer,
    `Interaction.Branches,
    `Interaction.Average,
    `Interaction.Rates,
    `Interaction.Correction,
    `Interaction.Bounds,
    `Interaction.Tail,
    `Interaction.Modulation,
    `Interaction.Moments,
    `Interaction.Maximal,
    `Interaction.Continuity,
    `Interaction.Application,
    `LatticeRead.Twice,
    `LatticeRead.Scalar,
    `LatticeRead.Monotone,
    `LatticeRead.Secants,
    `LatticeRead.Derivatives,
    `LatticeRead.Threshold,
    `LatticeRead.Transfer,
    `LatticeRead.Clock,
    `LatticeRead.Space,
    `LatticeRead.Profile,
    `LatticeRead.Tests,
    `LatticeRead.Response,
    `LatticeRead.Recursion,
    `LatticeRead.Contraction,
    `LatticeRead.Weak,
    `LatticeRead.Bernoulli,
    `LatticeRead.Expectation,
    `LatticeRead.Grid,
    `LatticeRead.Application,
    `RPPeak,
    `RPWeight,
    `RPProfile,
    `RPJumps,
    `RPCost,
    `RPSteps,
    `RPSpace,
    `RPReading,
    `RPSecant,
    `RPPacking,
    `RPMatrix]
  let mut state : CollectAxioms.State := {}
  let mut modules := 0
  let mut proofs := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if targets.contains mod then
      modules := modules + 1
      let mut count := 0
      for n in data.constNames do
        let some info := env.checked.get.find? n | throwError "missing {n}"
        if info.isUnsafe then throwError "unsafe {n}"
        match info with
        | .axiomInfo _ => throwError "local axiom {n}"
        | .thmInfo _ => count := count + 1
        | _ => pure ()
        let (_, st) := ((CollectAxioms.collect n).run env).run state
        state := st
      proofs := proofs + count
      logInfo m!"AUDIT {mod} {count} proof constants"
  unless modules == targets.length do throwError "missing modules: {modules}/{targets.length}"
  for a in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  logInfo m!"PASS {modules} modules / {proofs} proof constants / {state.axioms}"

#check LatticeRead.RightPhase.OneLevel
#check LatticeRead.RightPhase.uniform_recovery
#check LatticeRead.RightPhase.packing_count
#print axioms LatticeRead.RightPhase.inverse_bound
#print axioms LatticeRead.RightPhase.inverse_time
#print axioms LatticeRead.RightPhase.local_cost
#print axioms LatticeRead.RightPhase.uniform_centered
#print axioms LatticeRead.RightPhase.packing_count
#print axioms LatticeRead.RightPhase.uniform_recovery
