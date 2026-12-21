import CutOverlaps.AngularRate
import CutOverlaps.EntropyProfile

/-! The upper bound uses the actual projection entropy and
Lyapunov exponent. The lower bound by projection entropy is
unconditional and applies to the exact product partition. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Components.Realized
open Geometric Angles

variable {A 𝕜 D : Type*} [RCLike 𝕜] [MeasurableSpace A]
    {g : A → 𝕜 → 𝕜} {I Z T : Set 𝕜}

attribute [local instance] outer_compact

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype D]

theorem projected (r : Realized g I D) (f : Angles.Readout 𝕜 D)
    (standard : Distortion.Standard f r.observation) (p : Process A) (hp : p.Positive)
    (compact : IsCompact Z) (live : Z.Nonempty) (carrier : IsCompact T)
    (conn : IsPreconnected T) (sub : Z ⊆ T) (inside : T ⊆ r.core)
    (forward : ∀ a, MapsTo (g a) Z Z)
    (smooth : ∀ a, AnalyticOnNhd 𝕜 (g a) Z)
    (small : ∀ a, ∀ x ∈ Z, ‖deriv (g a) x‖ < 1)
    (moves : ¬ ∃ x ∈ Z, ∀ a, g a x = x)
    (zero : ∀ a : ℕ, 0 < a → ∃ q : ℕ, 0 < q ∧ OffDiscs r.system (a+3) q)
    (thin : r.observation.ratio p < Fintype.card D)
    (sampling : AngularInput p r.observation f) :
    0 < r.observation.lyapunov p ∧
    0 ≤ r.observation.projectionEntropy p ∧
    r.observation.projectionEntropy p ≤ rateOf r.system.inner p ∧
    Tendsto (fun n : ℕ => entropyOf p (originalLabel g I n) / (n:ℝ)) atTop
      (𝓝 (rateOf r.system.inner p)) ∧
    UniformProfile p r.observation.coding (r.observation.ratio p) ∧
    ∃ θ : ℝ, r.observation.coding.Good p.law θ ∧
      ∀ S : ℝ, OrdinaryReports r.system.inner p S →
        ExpReports r.system.inner p S ∧
          ∀ (B c₀ : ℝ) (ℓ : ℕ), 1 ≤ B → 0 < c₀ → 0 < ℓ →
            SectionLaw r.system.extension B c₀ ℓ → rateOf r.system.inner p ≤ S := by
  have incl := sub.trans inside
  obtain ⟨d⟩ := Distortion.analytic r.system compact (incl.trans r.system.sub) forward smooth small
  have pos := r.observation.lyapunov_positive d live incl p
  obtain ⟨nn,lower⟩ := r.observation.projection_bounds p
  have prof := r.observation.entropy_profile d live incl p
  obtain ⟨R,θ,limit,good,main⟩ := r.angular f standard p hp compact live carrier conn
    sub inside forward smooth small moves zero (div_nonneg nn pos.le) thin prof sampling
  have eq := tendsto_nhds_unique limit (r.rate p)
  rw [eq] at main
  exact ⟨pos,nn,lower,r.rate p,prof,θ,good,main⟩

theorem equality (r : Realized g I D) (f : Angles.Readout 𝕜 D)
    (standard : Distortion.Standard f r.observation) (p : Process A) (hp : p.Positive)
    (compact : IsCompact Z) (live : Z.Nonempty) (carrier : IsCompact T)
    (conn : IsPreconnected T) (sub : Z ⊆ T) (inside : T ⊆ r.core)
    (forward : ∀ a, MapsTo (g a) Z Z)
    (smooth : ∀ a, AnalyticOnNhd 𝕜 (g a) Z)
    (small : ∀ a, ∀ x ∈ Z, ‖deriv (g a) x‖ < 1)
    (moves : ¬ ∃ x ∈ Z, ∀ a, g a x = x)
    (zero : ∀ a : ℕ, 0 < a → ∃ q : ℕ, 0 < q ∧ OffDiscs r.system (a+3) q)
    (thin : r.observation.ratio p < Fintype.card D)
    (sampling : AngularInput p r.observation f)
    (report : OrdinaryReports r.system.inner p (r.observation.projectionEntropy p))
    {B c₀ : ℝ} {ℓ : ℕ} (big : 1 ≤ B) (pos : 0 < c₀) (len : 0 < ℓ)
    (sections : SectionLaw r.system.extension B c₀ ℓ) :
    rateOf r.system.inner p = r.observation.projectionEntropy p ∧
    Tendsto (fun n : ℕ => entropyOf p (originalLabel g I n) / (n:ℝ)) atTop
      (𝓝 (r.observation.projectionEntropy p)) ∧
    ExpReports r.system.inner p (r.observation.projectionEntropy p) := by
  obtain ⟨_,_,lower,limit,_,_,_,main⟩ := r.projected f standard p hp compact live carrier
    conn sub inside forward smooth small moves zero thin sampling
  obtain ⟨reports,upper⟩ := main _ report
  have eq := le_antisymm (upper B c₀ ℓ big pos len sections) lower
  rw [eq] at limit
  exact ⟨eq,limit,reports⟩

end CutOverlaps.Components.Realized
