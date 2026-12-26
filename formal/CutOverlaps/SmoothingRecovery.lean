import CutOverlaps.SmoothingKernels
import CutOverlaps.SmoothingMesh
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! An upper bound on the smoothed law is equivalent to the almost-everywhere bound on its displayed density. No choice of pointwise representative is needed. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn
namespace Glow
variable {K : Type*} [Fintype K]
open scoped ENNReal
variable {G : Subgroup (Turn K)} [MeasurableSpace G] {μ : Measure G} {s D N : ℕ}
    [MeasurableSpace (Turn K)] [BorelSpace (Turn K)]

theorem density_cap {X : Type*} [MeasurableSpace X] {m : Measure X} [IsFiniteMeasure m]
    {f : X → ℝ} (hf : Measurable f) :
    m.withDensity (fun x => ENNReal.ofReal (f x)) ≤ (2:ℝ≥0∞) • m ↔ ∀ᵐ x ∂m, f x ≤ 2 := by
  have e : (2:ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat _).symm
  rw [e,← withDensity_const]
  constructor
  · intro h
    have b : (fun x => ENNReal.ofReal (f x)) ≤ᵐ[m] (fun _ => ENNReal.ofReal 2) := by
      apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hf.ennreal_ofReal
      intro s hs _
      rw [← withDensity_apply _ hs,← withDensity_apply _ hs]
      exact h s
    exact b.mono fun x hx => (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hx
  exact fun h => withDensity_mono (h.mono fun _ hx => ENNReal.ofReal_le_ofReal hx)

variable [BorelSpace G] [IsProbabilityMeasure μ]

theorem smooth_cap (k : Kernel G μ D s) (hN : 0 < N)
    (c : Turn K) (ν : Measure (Turn K)) [IsFiniteMeasure ν]
    (h : (Port.translate μ c).withDensity (fun y => ENNReal.ofReal (Port.smoothed k N ν y)) ≤
      (2:ℝ≥0∞) • Port.translate μ c) :
    ∀ᵐ y : G ∂μ, (∫ x, k.density N (x⁻¹*(c*y.val)) ∂ν) ≤ 2 := by
  have ct : Continuous (fun y : G => c*y.val) := continuous_const.mul continuous_subtype_val
  haveI : IsFiniteMeasure (Port.translate μ c) := by
    unfold Port.translate
    infer_instance
  exact ae_of_ae_map ct.aemeasurable ((density_cap (Port.measurable_smoothed k hN ν)).mp h)

end Glow
end CutOverlaps.Dictionary.MetricCode
end

/-! The unsmoothed mass bound follows from domination of the law of the actual independent product. In particular one can supply any bounded version of its density. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn
namespace Glow
variable {K : Type*} [Fintype K]
open scoped ENNReal
variable {G : Subgroup (Turn K)} [MeasurableSpace G] {μ : Measure G} {s D N : ℕ}
    [MeasurableSpace (Turn K)] [BorelSpace (Turn K)]

variable [BorelSpace G] [CompactSpace G] [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem Kernel.noise_spread (k : Kernel G μ D s) (b : Balls G μ D) :
    ∃ M ≥ (1:ℝ), ∀ R : ℝ, 1 ≤ R → ∀ (c : Turn K) (ν : Measure (Turn K)) [IsFiniteMeasure ν],
      (∀ᵐ x ∂ν, c⁻¹*x ∈ G) →
      Port.noise k ⌈R⌉₊ ν ≤ (2:ℝ≥0∞) • Port.translate μ c →
      ∀ x : Turn K, c⁻¹*x ∈ G →
        ν.real {z | Whirl.frobenius z x < 1/R} ≤ M/R^D := by
  obtain ⟨M,hm,run⟩ := k.spread_ae b
  refine ⟨M,hm,?_⟩
  intro R hr c ν _ support le
  have hN : 0 < ⌈R⌉₊ := Nat.ceil_pos.mpr (zero_lt_one.trans_le hr)
  rw [Port.noise_eq k hN c ν support] at le
  exact run R hr c ν support (smooth_cap k hN c ν le)

theorem polynomial_noise (G : Subgroup (Turn K)) [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {s : ℕ} (hs : Gauge.dimension G + 2 < s) :
    ∃ k : Kernel G μ (Gauge.dimension G) s,
      ∃ M ≥ (1:ℝ), ∀ R : ℝ, 1 ≤ R → ∀ (c : Turn K) (ν : Measure (Turn K)) [IsProbabilityMeasure ν],
        (∀ᵐ x ∂ν, c⁻¹*x ∈ G) →
        (∃ f : Turn K → ℝ≥0∞, Port.noise k ⌈R⌉₊ ν = (Port.translate μ c).withDensity f ∧
          ∀ᵐ y ∂Port.translate μ c, f y ≤ 2) →
        ∀ x : Turn K, c⁻¹*x ∈ G →
          ν.real {z | Whirl.frobenius z x < 1/R} ≤ M/R^(Gauge.dimension G) := by
  obtain ⟨k⟩ := kernel G μ hs
  obtain ⟨M,hm,run⟩ := k.noise_spread (Gauge.balls G μ)
  refine ⟨k,M,hm,?_⟩
  intro R hr c ν _ support h
  obtain ⟨f,e,cap⟩ := h
  refine run R hr c ν support ?_
  rw [e,← withDensity_const]
  exact withDensity_mono cap

end Glow
end CutOverlaps.Dictionary.MetricCode
end
