module

import all FourAlgebra
import all FourAlgebra.Alternating
import all FourAlgebra.Angle
import all FourAlgebra.Blocks
import all FourAlgebra.Counted
import all FourAlgebra.Dual
import all FourAlgebra.Image
import all FourAlgebra.Invertible
import all FourAlgebra.Leading
import all FourAlgebra.Lift
import all FourAlgebra.Obstruction
import all FourAlgebra.Optimum
import all FourAlgebra.Pairing
import all FourAlgebra.Perfect
import all FourAlgebra.Realize
import all FourAlgebra.Results
import all FourAlgebra.Standard
import all FourAlgebra.Transport
import all FourAnalysis
import all FourAnalysis.Angle
import all FourAnalysis.Average
import all FourAnalysis.BSG
import all FourAnalysis.Cauchy
import all FourAnalysis.Centre
import all FourAnalysis.Closed
import all FourAnalysis.Corrected
import all FourAnalysis.Correction
import all FourAnalysis.Covering
import all FourAnalysis.Cross
import all FourAnalysis.Endpoint
import all FourAnalysis.Energy
import all FourAnalysis.Frequency
import all FourAnalysis.FromLayer
import all FourAnalysis.Graph
import all FourAnalysis.Height
import all FourAnalysis.Image
import all FourAnalysis.Integration
import all FourAnalysis.Inversion
import all FourAnalysis.Layer
import all FourAnalysis.MartonInverse
import all FourAnalysis.Near
import all FourAnalysis.Neighbourhood
import all FourAnalysis.Parseval
import all FourAnalysis.Polar
import all FourAnalysis.Popular
import all FourAnalysis.Quadratic
import all FourAnalysis.Replacement
import all FourAnalysis.Residual
import all FourAnalysis.Roots
import all FourAnalysis.Separation
import all FourAnalysis.SetCover
import all FourAnalysis.SmallLifts
import all FourAnalysis.Weyl
import all FourCircle
import all FourClasses
import all FourClasses.Basic
import all FourClasses.Classification
import all FourClasses.Closed
import all FourClasses.Columns
import all FourClasses.Commutator
import all FourClasses.Corrected
import all FourClasses.Cyclic
import all FourClasses.Decay
import all FourClasses.Elementary
import all FourClasses.Equivalence
import all FourClasses.Exact
import all FourClasses.Exterior
import all FourClasses.Forms
import all FourClasses.Forward
import all FourClasses.Kernel
import all FourClasses.Local
import all FourClasses.Minimum
import all FourClasses.PID
import all FourClasses.Primary
import all FourClasses.Pull
import all FourClasses.Rank
import all FourClasses.Repeat
import all FourClasses.Sum
import all FourClasses.Tensor
import all FourCount
import all FourCount.Avoid
import all FourCount.Encode
import all FourCount.FreePair
import all FourCount.Near
import all FourCount.Rank
import all FourCount.Triangle
import all FourCount.Triple
import all FourDimension
import all FourDimension.Concrete
import all FourDimension.Eigen
import all FourDimension.Frame
import all FourDimension.Game
import all FourDimension.Independent
import all FourDimension.Necessary
import all FourDimension.Rank
import all FourDimension.Tensor
import all FourDimension.Transport
import all FourDimension.Weight
import all FourGame
import all FourGame.Binary
import all FourGame.CompressedState
import all FourGame.Compression
import all FourGame.Diagonal
import all FourGame.Duality
import all FourGame.Main
import all FourGame.Measurement
import all FourGame.Monomial
import all FourGame.Normalize
import all FourGame.Perfect
import all FourGame.Plane
import all FourGame.Product
import all FourGame.Quadratic
import all FourGame.Radical
import all FourGame.Split
import all FourGame.State
import all FourGame.Strategy
import all FourGame.Symplectic
import all FourGame.Table
import all FourGame.Tensor
import all FourGame.Transfer
import all FourGame.Weyl
import all FourInversion
import all FourLower
import all FourLower.Bias
import all FourLower.Chirp
import all FourLower.Copies
import all FourLower.Defect
import all FourLower.Distribution
import all FourLower.Exact
import all FourLower.Local
import all FourLower.Repeat
import all FourLower.Rounding
import all FourLower.Symmetric
import all FourLower.Twist
import all FourResults
import all FourResults.Rank
import all FourResults.Repetition
import all FourReverse
import all FourReverse.Central
import all FourReverse.Character
import all FourReverse.Cocycle
import all FourReverse.Core
import all FourReverse.Diagonal
import all FourReverse.Linear
import all FourReverse.Model
import all FourReverse.Normalize
import all FourReverse.Products
import all FourReverse.Recover
import all FourReverse.Scalars
import all FourReverse.Silence
import all FourReverse.Support
import all FourReverse.Tensor
import all FourSupport
import all FourSupport.Block
import all FourSupport.Covariance
import all FourSupport.Faithful
import all FourSupport.Main
import all FourSupport.Maximum
import all FourSupport.Orbit
import all FourSupport.Positive
import all FourSupport.Projection
import all FourSupport.Reduced
import all FourSupport.Weight
import all FourXor
import all FourXor.Decay
import all FourXor.Family
import all FourXor.Limit
import all FourXor.Main
import all FourXor.Mixed
import all FourXor.Size
import all FourXor.Source
import all FourXor.Threshold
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
  let roots : List Name := [
    `FourCircle, `FourCount, `FourAlgebra, `FourGame, `FourAnalysis, `FourClasses,
    `FourReverse, `FourLower, `FourResults, `FourInversion, `FourDimension, `FourSupport, `FourXor]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if roots.any (·.isPrefixOf mod) then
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
  unless modules == 172 do throwError "unexpected module count {modules}"
  logInfo m!"AXIOM_AUDIT_PASS {modules} modules / {count} declarations / {proofs} proof constants, {seen.toList}"
