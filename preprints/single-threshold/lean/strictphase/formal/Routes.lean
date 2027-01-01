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
    `LatticeRead.Application]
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

#check LatticeRead.diff
#check LatticeRead.stretch
#check LatticeRead.triangle
#check LatticeRead.lag
#check LatticeRead.telescope
#check LatticeRead.count
#check LatticeRead.lag_diff
#check LatticeRead.second
#check LatticeRead.member
#check LatticeRead.Walk
#check LatticeRead.Submean
#check LatticeRead.taps
#check LatticeRead.smooth
#check LatticeRead.width
#check LatticeRead.smooth_eq
#check LatticeRead.width_pos
#check LatticeRead.difference
#check LatticeRead.convex
#check LatticeRead.Bounded
#check LatticeRead.diminishing
#check LatticeRead.floor_bound
#check LatticeRead.smooth_bounded
#check LatticeRead.falling
#check LatticeRead.Bounded.above
#check LatticeRead.Bounded.below
#check LatticeRead.peaks
#check LatticeRead.force
#check LatticeRead.propagate
#check LatticeRead.shifted_upper
#check LatticeRead.extremal
#check LatticeRead.smooth_limit
#check LatticeRead.convergence
#check LatticeRead.formula
#check LatticeRead.recover
#check LatticeRead.majorize
#check LatticeRead.bounded_of_frequent
#check LatticeRead.sample
#check LatticeRead.limitAt
#check LatticeRead.Below
#check LatticeRead.lattice
#check LatticeRead.Controlled
#check LatticeRead.Controlled.limit
#check LatticeRead.Controlled.infimum
#check LatticeRead.Controlled.monotone
#check LatticeRead.Controlled.window_right
#check LatticeRead.Controlled.right_limit
#check LatticeRead.grid_atTop
#check LatticeRead.spread
#check LatticeRead.of_window
#check LatticeRead.recurrent
#check LatticeRead.laplace_return
#check LatticeRead.Controlled.shifted
#check LatticeRead.Controlled.periodic
#check LatticeRead.Controlled.increment
#check LatticeRead.Secants
#check LatticeRead.Secants.mono
#check LatticeRead.Secants.decay
#check LatticeRead.Secants.right
#check LatticeRead.small_part
#check LatticeRead.coefficient
#check LatticeRead.Data
#check LatticeRead.Data.tail
#check LatticeRead.Data.right
#check LatticeRead.Data.periodic
#check LatticeRead.Data.inherited
#check LatticeRead.rails
#check LatticeRead.right_derivative
#check LatticeRead.Data.limits
#check LatticeRead.Data.derivative
#check LatticeRead.Secants.one_step
#check LatticeRead.Secants.linear
#check LatticeRead.Secants.lipschitz
#check LatticeRead.Strict
#check LatticeRead.Data.outcome
#check LatticeRead.trim
#check LatticeRead.keep
#check LatticeRead.high
#check LatticeRead.together
#check LatticeRead.pieces_nn
#check LatticeRead.total
#check LatticeRead.Profile
#check LatticeRead.supported
#check LatticeRead.Profile.lower
#check LatticeRead.Profile.upper
#check LatticeRead.Profile.sum
#check LatticeRead.Profile.curve
#check LatticeRead.keep_mono
#check LatticeRead.fixed_from_right
#check LatticeRead.Profile.monotone
#check LatticeRead.Profile.right
#check LatticeRead.Profile.strict_mass
#check LatticeRead.lower_point
#check LatticeRead.upper_point
#check LatticeRead.Profile.intervals
#check LatticeRead.Kernel
#check LatticeRead.Profile.cap_test
#check LatticeRead.Profile.low_test
#check LatticeRead.inverse_volume
#check LatticeRead.Cascade
#check LatticeRead.send
#check LatticeRead.Cascade.finite
#check LatticeRead.Cascade.push
#check LatticeRead.due
#check LatticeRead.gap
#check LatticeRead.Cascade.sign
#check LatticeRead.Cascade.finite_due
#check LatticeRead.Cascade.value
#check LatticeRead.Cascade.under
#check LatticeRead.Cascade.data
#check LatticeRead.Controlled.vanish
#check LatticeRead.step
#check LatticeRead.Arithmetic
#check LatticeRead.Arithmetic.oscillates
#check LatticeRead.Arithmetic.active
#check LatticeRead.Arithmetic.critical
#check LatticeRead.Arithmetic.walk
#check LatticeRead.oneState
#check LatticeRead.flat
#check LatticeRead.clock
#check LatticeRead.forget
#check LatticeRead.commutes
#check LatticeRead.transfer_V
#check LatticeRead.replay
#check LatticeRead.inherit_laws
#check LatticeRead.axes
#check LatticeRead.plain
#check LatticeRead.det_abs
#check LatticeRead.invert
#check LatticeRead.original
#check LatticeRead.original_apply
#check LatticeRead.original_map
#check LatticeRead.determinant
#check LatticeRead.affine_trap
#check LatticeRead.letter
#check LatticeRead.direct_tower
#check LatticeRead.fixed_law
#check LatticeRead.fieldAt
#check LatticeRead.make_system
#check LatticeRead.bounded_above
#check LatticeRead.window_return
#check LatticeRead.recurring
#check LatticeRead.prepare
#check LatticeRead.superlevel
#check LatticeRead.scalar_recovery
#check LatticeRead.Test
#check LatticeRead.pull
#check LatticeRead.base
#check LatticeRead.offset
#check LatticeRead.Geometry
#check LatticeRead.Test.finite
#check LatticeRead.Test.multiply
#check LatticeRead.Test.shift
#check LatticeRead.Test.child
#check LatticeRead.Test.next
#check LatticeRead.bias
#check LatticeRead.Geometry.translated
#check LatticeRead.Geometry.amplitude
#check LatticeRead.Geometry.impulse
#check LatticeRead.Geometry.balance
#check LatticeRead.tested
#check LatticeRead.effect
#check LatticeRead.times_two
#check LatticeRead.offset_test
#check LatticeRead.raw
#check LatticeRead.tested_bound
#check LatticeRead.Supported
#check LatticeRead.Profile.bound_cap
#check LatticeRead.Profile.bound_low
#check LatticeRead.due_zero
#check LatticeRead.initial_bound
#check LatticeRead.residual_bound
#check LatticeRead.weighted_abs
#check LatticeRead.reach
#check LatticeRead.reach_nn
#check LatticeRead.fits
#check LatticeRead.trial
#check LatticeRead.response
#check LatticeRead.geometric
#check LatticeRead.responds
#check LatticeRead.response_bound
#check LatticeRead.identity
#check LatticeRead.trial_step
#check LatticeRead.Cascade.weighted
#check LatticeRead.rearrange
#check LatticeRead.deviation
#check LatticeRead.residual_formula
#check LatticeRead.combine
#check LatticeRead.excess
#check LatticeRead.cost
#check LatticeRead.Controlled.one_jump
#check LatticeRead.Controlled.small_cost
#check LatticeRead.StepBound
#check LatticeRead.UniformZero
#check LatticeRead.iterate
#check LatticeRead.linear_geometric
#check LatticeRead.dwindles
#check LatticeRead.errors
#check LatticeRead.advance
#check LatticeRead.spatial
#check LatticeRead.UnitTest
#check LatticeRead.reading
#check LatticeRead.unit_base
#check LatticeRead.expansion
#check LatticeRead.decomposition
#check LatticeRead.TailLaw
#check LatticeRead.cancellation
#check LatticeRead.constant_mass
#check LatticeRead.quotient
#check LatticeRead.scale_test
#check LatticeRead.mass_ne
#check LatticeRead.of_test
#check LatticeRead.scale
#check LatticeRead.scale_integral
#check LatticeRead.Profile.limited
#check LatticeRead.Profile.levels
#check LatticeRead.Profile.integrate
#check LatticeRead.TailLaw.weak
#check LatticeRead.decompose_measure
#check LatticeRead.base_eq
#check LatticeRead.imageLaw
#check LatticeRead.image_eq
#check LatticeRead.probability
#check LatticeRead.picture
#check LatticeRead.every_phase
#check LatticeRead.peel
#check LatticeRead.prefixSum
#check LatticeRead.prefix_new
#check LatticeRead.prefix_int
#check LatticeRead.paired
#check LatticeRead.paired_int
#check LatticeRead.average_of
#check LatticeRead.pair_recursion
#check LatticeRead.represent
#check LatticeRead.derivative_law
#check LatticeRead.word_volume
#check LatticeRead.log_ratio
#check LatticeRead.prefix_eq
#check LatticeRead.wordExpect
#check LatticeRead.WordLimit
#check LatticeRead.actual
#check LatticeRead.compare_tests
#check LatticeRead.elevate
#check LatticeRead.sandwich
#check LatticeRead.equally
#check LatticeRead.ConstantTerm
#check LatticeRead.real_time
#check LatticeRead.arithmetic_recovery
