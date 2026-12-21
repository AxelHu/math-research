import CutOverlaps.SiteFinite

/-! Ordinary reports from the finite angular hypothesis and
deterministic localization on a common suffix. The latter
condition mentions no measures or angle lists. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Components.Realized
open Geometric Angles Lift

attribute [local instance] outer_compact

variable {A 𝕜 D : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype D] [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem from_witnesses {g : A → 𝕜 → 𝕜} {I : Set 𝕜}
    (r : Realized g I D) (p : Process A)
    (smooth : ∀ a, AnalyticOnNhd 𝕜 (g a) r.core)
    (small : ∀ a, ∀ x ∈ r.core, ‖deriv (g a) x‖ < 1)
    (moves : ¬ ∃ x ∈ I, ∀ a, g a x = x)
    (f : Angles.Readout 𝕜 D) (standard : Distortion.Standard f r.observation)
    (hp : p.Positive) (thin : r.observation.ratio p < Fintype.card D)
    (sampling : FiniteAngles p r.observation f)
    {z : r.core} (observations : Guarded.Witnesses r.system z) :
    Signal.Source r.system.inner p (r.observation.projectionEntropy p) := by
  have compact := isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace r.core)
  have inv (a : A) : MapsTo (g a) r.core r.core :=
    fun _ hx => r.system.forward a (r.system.sub hx)
  obtain ⟨d⟩ := Distortion.analytic r.system compact r.system.sub inv smooth small
  have plans := Guarded.from_angles d standard thin sampling observations
  exact Guarded.source r.observation d p (r.moving_iff.mpr moves)
    (Guarded.plans_sites r.observation p hp plans)

theorem witness_real {g : A → ℝ → ℝ} {I : Set ℝ} (r : Realized g I Unit) (e : Enclosure r)
    (compact : IsCompact I) (inter : (interior I).Nonempty)
    (inv : ∀ a, MapsTo (g a) I I) (moves : ¬ ∃ x ∈ I, ∀ a, g a x = x)
    (p : Process A) (hp : p.Positive)
    (inputs : r.observation.ratio p < 1 →
      FiniteAngles p r.observation (modulus ℝ) ∧ (∃ z : r.core, Guarded.Witnesses r.system z) ∧ r.Closing) :
    r.IntervalFormula p := by
  apply r.signal_real e compact inter inv moves p hp
  intro thin
  obtain ⟨sampling,⟨z,observations⟩,close⟩ := inputs thin
  have smooth (a) : AnalyticOnNhd ℝ (g a) r.core :=
    fun x hx => (e.smooth x (r.system.sub hx) a).1
  have small (a) (x) (hx : x ∈ r.core) : ‖deriv (g a) x‖ < 1 := by
    rw [Real.norm_eq_abs]
    exact (e.smooth x (r.system.sub hx) a).2.2
  have gap : r.observation.ratio p < (Fintype.card Unit:ℝ) := by simpa using thin
  exact ⟨sampling,r.from_witnesses p smooth small moves (modulus ℝ)
    (Distortion.standard_line _) hp gap sampling observations,close⟩

theorem witness_complex {g : A → ℂ → ℂ} {J : Set ℂ}
    (r : Realized g J D) (f : Angles.Readout ℂ D)
    (standard : Distortion.Standard f r.observation) (p : Process A) (hp : p.Positive)
    (conn : IsPreconnected r.core)
    (small : ∀ a, ∀ x ∈ r.core, ‖deriv (g a) x‖ < 1)
    (moves : ¬ ∃ x ∈ J, ∀ a, g a x = x)
    (thin : r.observation.ratio p < Fintype.card D)
    (sampling : FiniteAngles p r.observation f)
    {z : r.core} (observations : Guarded.Witnesses r.system z) (close : r.Closing) :
    rateOf r.system.inner p = r.observation.projectionEntropy p ∧
    Tendsto (fun n : ℕ => entropyOf p (originalLabel g J n) / (n:ℝ)) atTop
      (𝓝 (r.observation.projectionEntropy p)) ∧
    ExpReports r.system.inner p (r.observation.projectionEntropy p) := by
  have compact := isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace r.core)
  have live : r.core.Nonempty := ⟨_,(r.observation.point (Classical.arbitrary _)).property⟩
  have inv (a : A) : MapsTo (g a) r.core r.core :=
    fun _ hx => r.system.forward a (r.system.sub hx)
  have smooth (a) : AnalyticOnNhd ℂ (g a) r.core := by
    have diff : DifferentiableOn ℂ (g a) (interior r.outer) := by
      intro x hx
      obtain ⟨_,_,d⟩ := r.system.regular a x (interior_subset hx)
      exact d.hasDerivAt.differentiableAt.differentiableWithinAt
    exact (diff.analyticOnNhd isOpen_interior).mono r.system.inside
  have moving : ¬ ∃ x ∈ r.core, ∀ a, g a x = x := by
    rintro ⟨x,hx,fixed⟩
    exact r.moving_iff.mpr moves ⟨⟨x,hx⟩,fun a => Subtype.ext (fixed a)⟩
  exact r.signal_rate f standard p hp compact live (Subset.refl _) conn inv small moving
    thin sampling (r.from_witnesses p smooth small moves f standard hp thin sampling
      observations) close

end CutOverlaps.Components.Realized
