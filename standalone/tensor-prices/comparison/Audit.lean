module

import all OrderedFaces
import all OrderedFaces.Circuits
import all OrderedFaces.Distance
import all OrderedFaces.Energy
import all OrderedFaces.Face
import all OrderedFaces.Gauge
import all OrderedFaces.Greedy
import all OrderedFaces.Maximizer
import all OrderedFaces.Pivot
import all OrderedFaces.Power
import all OrderedFaces.Profile
import all OrderedFaces.Reference
import all OrderedFaces.Results
import all OrderedFaces.Single
import all OrderedFibers
import all OrderedFibers.Alphabet
import all OrderedFibers.Compress
import all OrderedFibers.Fiber
import all OrderedFibers.Improved
import all OrderedFibers.Loss
import all OrderedFibers.Power
import all OrderedFibers.Results
import all OrderedFibers.RootBound
import all OrderedFibers.Series
import all OrderedFibers.Signs
import all OrderedFibers.Slope
import all OrderedGluing
import all OrderedGluing.Averages
import all OrderedGluing.Barrier
import all OrderedGluing.Block
import all OrderedGluing.Budget
import all OrderedGluing.Catalan
import all OrderedGluing.CyclicDecay
import all OrderedGluing.CyclicEnergy
import all OrderedGluing.CyclicGram
import all OrderedGluing.CyclicOptimum
import all OrderedGluing.CyclicSampler
import all OrderedGluing.CyclicSharp
import all OrderedGluing.Example
import all OrderedGluing.Fibre
import all OrderedGluing.Full
import all OrderedGluing.Gram
import all OrderedGluing.Linear
import all OrderedGluing.Move
import all OrderedGluing.Pair
import all OrderedGluing.Paths
import all OrderedGluing.PowerSum
import all OrderedGluing.Product
import all OrderedGluing.Rect
import all OrderedGluing.Residues
import all OrderedGluing.Results
import all OrderedGluing.Sample
import all OrderedGluing.Schur
import all OrderedGluing.Sharp
import all OrderedGluing.SixSampler
import all OrderedGluing.Stack
import all OrderedGluing.Step
import all OrderedGluing.Tests
import all OrderedGluing.Trace
import all OrderedGluing.Tree
import all OrderedGluing.Uniform
import all OrderedGluing.Variance
import all OrderedPhases
import all OrderedPhases.Average
import all OrderedPhases.Band
import all OrderedPhases.Binary
import all OrderedPhases.Bridge
import all OrderedPhases.Circle
import all OrderedPhases.Commutators
import all OrderedPhases.Counts
import all OrderedPhases.Cover
import all OrderedPhases.Cyclic
import all OrderedPhases.Deep
import all OrderedPhases.Depth
import all OrderedPhases.Dilation
import all OrderedPhases.Gluing
import all OrderedPhases.Incidence
import all OrderedPhases.Initial
import all OrderedPhases.Iteration
import all OrderedPhases.Layers
import all OrderedPhases.Loss
import all OrderedPhases.Minimal
import all OrderedPhases.Model
import all OrderedPhases.Moments
import all OrderedPhases.Newton
import all OrderedPhases.Obstruction
import all OrderedPhases.Perfect
import all OrderedPhases.Ports
import all OrderedPhases.Power
import all OrderedPhases.Reference
import all OrderedPhases.Relabel
import all OrderedPhases.Repair
import all OrderedPhases.Results
import all OrderedPhases.Rows
import all OrderedPhases.Separation
import all OrderedPhases.Stage
import all OrderedPhases.Tensor
import all OrderedPhases.Third
import all OrderedPhases.Translation
import all OrderedPhases.Truncate
import all OrderedPhases.Value
import all OrderedPhases.Words
import all OrderedTransfer
import all OrderedTransfer.Freeze
import all OrderedTransfer.Limits
import all OrderedTransfer.Linear
import all OrderedTransfer.Mixture
import all OrderedTransfer.Results
import all OrderedTransfer.Weighted
import all OrderedTranslation
import all OrderedTranslation.Approximation
import all OrderedTranslation.BandWeight
import all OrderedTranslation.Binomial
import all OrderedTranslation.Carries
import all OrderedTranslation.Coefficients
import all OrderedTranslation.Consequences
import all OrderedTranslation.Degrees
import all OrderedTranslation.Filtration
import all OrderedTranslation.FramePort
import all OrderedTranslation.Homogeneous
import all OrderedTranslation.Isolation
import all OrderedTranslation.Layer
import all OrderedTranslation.Leading
import all OrderedTranslation.Mask
import all OrderedTranslation.Matrices
import all OrderedTranslation.Mixed
import all OrderedTranslation.Models
import all OrderedTranslation.Monomials
import all OrderedTranslation.Nonvanishing
import all OrderedTranslation.Parameters
import all OrderedTranslation.Patching
import all OrderedTranslation.PowerGain
import all OrderedTranslation.Prime
import all OrderedTranslation.Projected
import all OrderedTranslation.Ray
import all OrderedTranslation.Representation
import all OrderedTranslation.Saturation
import all OrderedTranslation.Scalars
import all OrderedTranslation.Spike
import all OrderedTranslation.Steps
import all OrderedTranslation.Taylor
import all OrderedTranslation.Terms
import all OrderedTranslation.Threshold
import all OrderedTranslation.Weight
import all PhaseDetection
import all PhaseDetection.Circuits
import all PhaseDetection.GlueRows
import all PhaseDetection.LocalExtension
import all PhaseDetection.Mixing
import all PhaseDetection.RefinementBasic
import all PhaseDetection.TensorContraction
import all PhaseDetection.TensorGrouping
import all PhaseDetection.TensorMonomial
import all PhaseRigidity
import all PhaseRigidity.Adjoint
import all PhaseRigidity.Alignment
import all PhaseRigidity.Bijection
import all PhaseRigidity.Blocks
import all PhaseRigidity.Catalyst
import all PhaseRigidity.Channel
import all PhaseRigidity.Choose
import all PhaseRigidity.Circle
import all PhaseRigidity.Classification
import all PhaseRigidity.Compare
import all PhaseRigidity.Compatible
import all PhaseRigidity.Complete
import all PhaseRigidity.Data
import all PhaseRigidity.Decode
import all PhaseRigidity.Dual
import all PhaseRigidity.Equivalence
import all PhaseRigidity.Extract
import all PhaseRigidity.Finite
import all PhaseRigidity.Gram
import all PhaseRigidity.Graph
import all PhaseRigidity.IntegralBasis
import all PhaseRigidity.Lift
import all PhaseRigidity.Local
import all PhaseRigidity.Matrix
import all PhaseRigidity.Monomial
import all PhaseRigidity.Network
import all PhaseRigidity.Orders
import all PhaseRigidity.Parity
import all PhaseRigidity.Phase
import all PhaseRigidity.Piece
import all PhaseRigidity.Polar
import all PhaseRigidity.Rank
import all PhaseRigidity.Ray
import all PhaseRigidity.Reconstruct
import all PhaseRigidity.Relabel
import all PhaseRigidity.Residual
import all PhaseRigidity.Results
import all PhaseRigidity.Rigidity
import all PhaseRigidity.Saturation
import all PhaseRigidity.Slices
import all PhaseRigidity.Spaces
import all PhaseRigidity.Support
import all PhaseRigidity.Target
import all PhaseRigidity.Tests
import all PhaseRigidity.Thin
import all PhaseRigidity.Unaligned
import all PhaseRigidity.Unitary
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
    if (`PhaseDetection).isPrefixOf mod || (`PhaseRigidity).isPrefixOf mod || (`OrderedPhases).isPrefixOf mod || (`OrderedTranslation).isPrefixOf mod || (`OrderedGluing).isPrefixOf mod || (`OrderedFibers).isPrefixOf mod || (`OrderedTransfer).isPrefixOf mod || (`OrderedFaces).isPrefixOf mod then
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
  unless modules == 201 do throwError "unexpected module count {modules}"
  logInfo m!"AXIOM_AUDIT_PASS {modules} modules / {count} declarations / {proofs} proof constants, {seen.toList}"
