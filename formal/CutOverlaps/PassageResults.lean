import CutOverlaps.PassageCounterexamples
import CutOverlaps.PassageCoupling
import CutOverlaps.PassageEdits
import CutOverlaps.PassageKernel
import CutOverlaps.PassageSpan

/-! The two-ends theorem at every deterministic sequence of lengths, under stationarity and the two assumptions at the cut. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

namespace Probe
open BoundedContinuousFunction

variable {K : Type*} [MetricSpace K] [CompactSpace K]

variable {A : Type*} [MeasurableSpace A] [Group K] [IsTopologicalGroup K]
    [MeasurableSpace K] [BorelSpace K] {p : Law A} {U : A → K} {ν : Measure (N U)}
    {n : ℕ} {a : A}

variable [MeasurableSingletonClass A] [Countable A] [Nonempty A]

structure Result (p : Law A) (U : A → K) (a : A) (ν : Measure (N U)) : Prop where
  finite_kernel : TwoEnds p U a ν (weighted p U) (error p U a ν)
  atom : ∀ n (w : Word A n), Measurable (wordDensity p w) ∧
    ∀ S : Set (Bridge.Ends A), MeasurableSet S →
      (∫⁻ z in S, wordDensity p w z ∂independent p) =
        p.μ {x | Bridge.ends n x ∈ S ∧ segment n x = w}
  formula : ∀ n, ∀ᵐ z ∂independent p, weighted p U n z =
    Measure.sum fun w : Word A n => wordDensity p w z • Measure.dirac (wordValue U w)
  density : ∀ n S, MeasurableSet S → (∫ z in S, massFn p n z ∂independent p) =
    (p.μ.map (Bridge.ends n)).real S
  norm : ∀ n z, IsLeast {C : ℝ | ∀ φ : K → ℝ, (∀ x, |φ x| ≤ 1) → LipschitzWith 1 φ →
    |value (weighted p U n z) (phaseLaw U a ν n) φ| ≤ C} (error p U a ν n z)
  independent_path : ∀ᵐ z ∂independent p,
    Tendsto (fun n => error p U a ν n (dropEnds n z)) atTop (𝓝 0)
  actual_path : ∀ᵐ x ∂p.μ,
    Tendsto (fun n => error p U a ν n (Bridge.ends n x)) atTop (𝓝 0)
  normalized : ∀ κ : ℕ → ProbabilityTheory.Kernel (Bridge.Ends A) K, (∀ n, IsMarkovKernel (κ n)) →
    Version p U (fun n z => κ n z) →
    Tendsto (fun n => ∫ z, gap (κ n z) (phaseLaw U a ν n) ∂independent p) atTop (𝓝 0) ∧
    (∀ᵐ z ∂independent p, Tendsto (fun n => gap (κ n (dropEnds n z)) (phaseLaw U a ν n))
      atTop (𝓝 0)) ∧
    (∀ᵐ x ∂p.μ, Tendsto (fun n => gap (κ n (Bridge.ends n x)) (phaseLaw U a ν n))
      atTop (𝓝 0))
  jordan : ∀ n, beta p n = (∫ z, |massFn p n z - 1| ∂independent p) / 2
  mixing : Tendsto (beta p) atTop (𝓝 0)

variable [IsIsometricSMul Kᵐᵒᵖ K] [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

theorem conclusion (a : A) (tr : CommonStates.Readout.Trivial p.pair)
    (pos : Bridge.AllLetters p) (gen : Dense (Subgroup.closure (range U) : Set K)) :
    Result p U a ν := by
  refine ⟨bridge a tr pos gen,fun n w => ⟨wordDensity_m p w,fun _ m => word_event p w m⟩,
    word_formula p U,fun n _ m => mass_real p n m,?_,path_q a tr pos gen,path_p a tr pos gen,
    ?_,beta_eq p,beta_zero a ν tr pos gen⟩
  · intro n z
    refine ⟨fun _ b l => all_le b l,fun C h => gap_le ?_⟩
    exact fun f hf => h f (sample_test hf).1 (sample_test hf).2
  intro κ h v
  letI : ∀ n, IsMarkovKernel (κ n) := h
  exact versions a tr pos gen v

omit [Nonempty A] in
theorem stationary (a : A) (μ : Measure (Path A)) [IsProbabilityMeasure μ]
    (stat : μ.map (shift 1) = μ)
    (ac : halves μ ≪ (halves μ).fst.prod (halves μ).snd)
    (tr : CommonStates.Readout.Trivial (halves μ))
    (pos : ∀ i, μ {x | x 0 = i} ≠ 0)
    (gen : Dense (Subgroup.closure (range U) : Set K)) :
    letI : Nonempty A := ⟨a⟩
    Result (stationaryLaw stat ac tr) U a ν := by
  letI : Nonempty A := ⟨a⟩
  exact conclusion a tr pos gen
end Probe
end CutOverlaps.History.Junction.Rotor
end

/-! The rotation comparison under the original stationary hypotheses. The changes of law, the two-ends result and its applications are imported here for a joint check. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode CutOverlaps.Dictionary.Transfer
open Whirl Rotor Orbit CompactTurn

variable {A K : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    [Fintype K] [MeasurableSpace (Turn K)] [BorelSpace (Turn K)]

theorem Whirl.stationary_rotations (g : A → Turn K) (μ : Measure (Path A)) [IsProbabilityMeasure μ]
    (stat : μ.map (shift 1) = μ)
    (ac : halves μ ≪ (halves μ).fst.prod (halves μ).snd)
    (tr : CommonStates.Readout.Trivial (halves μ))
    (pos : ∀ i, μ {x | x 0 = i} ≠ 0) :
    ∃ (ν : Measure (CompactTurn.kernel (markers g))) (β : ℝ) (ρ : ℕ → Measure (Path A × Turn K)),
      IsProbabilityMeasure ν ∧ ν.IsHaarMeasure ∧
      Rotation (stationaryLaw stat ac tr) ν β ρ :=
  rotations g tr pos
end CutOverlaps.History.Junction
end
