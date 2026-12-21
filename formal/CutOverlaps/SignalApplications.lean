import CutOverlaps.SignalSource

/-! The finite source protocol at the intrinsic projection
entropy suffices. A return count is only invoked in the
presence of superexponential product crowds. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Components.Realized
open Geometric Angles Lift Phase

attribute [local instance] outer_compact

variable {A D : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype D] {g : A → ℂ → ℂ} {J Z : Set ℂ}

theorem signal_rate (r : Realized g J D) (f : Angles.Readout ℂ D)
    (standard : Distortion.Standard f r.observation) (p : Process A) (hp : p.Positive)
    (compact : IsCompact Z) (live : Z.Nonempty) (sub : Z ⊆ r.core)
    (conn : IsPreconnected r.core)
    (forward : ∀ a, MapsTo (g a) Z Z)
    (small : ∀ a, ∀ x ∈ Z, ‖deriv (g a) x‖ < 1)
    (moves : ¬ ∃ x ∈ Z, ∀ a, g a x = x)
    (thin : r.observation.ratio p < Fintype.card D)
    (sampling : FiniteAngles p r.observation f)
    (sites : Signal.Source r.system.inner p (r.observation.projectionEntropy p))
    (close : r.Closing) :
    rateOf r.system.inner p = r.observation.projectionEntropy p ∧
    Tendsto (fun n : ℕ => entropyOf p (originalLabel g J n) / (n:ℝ)) atTop
      (𝓝 (r.observation.projectionEntropy p)) ∧
    ExpReports r.system.inner p (r.observation.projectionEntropy p) := by
  have smooth (a) : AnalyticOnNhd ℂ (g a) Z := by
    have diff : DifferentiableOn ℂ (g a) (interior r.outer) := by
      intro x hx
      obtain ⟨_,_,d⟩ := r.system.regular a x (interior_subset hx)
      exact d.hasDerivAt.differentiableAt.differentiableWithinAt
    exact (diff.analyticOnNhd isOpen_interior).mono (sub.trans r.system.inside)
  obtain ⟨θ,_,use⟩ := rate_from_products ℕ p hp r.system.inner r.system.extension r.observation
  have tests := r.holomorphic_tests f standard p hp compact live sub conn forward smooth small moves
    thin sampling θ
  obtain ⟨exp,control⟩ := (use _ sites.ordinary).2 tests
  have eq := le_antisymm (r.closing_bound exp close control) (r.observation.projection_bounds p).2
  exact ⟨eq,eq ▸ r.rate p,exp⟩

variable {f : A → ℝ → ℝ} {I : Set ℝ}

theorem signal_real (r : Realized f I Unit) (e : Enclosure r)
    (compact : IsCompact I) (inter : (interior I).Nonempty)
    (inv : ∀ a, MapsTo (f a) I I) (moves : ¬ ∃ x ∈ I, ∀ a, f a x = x)
    (p : Process A) (hp : p.Positive)
    (inputs : r.observation.ratio p < 1 →
      FiniteAngles p r.observation (modulus ℝ) ∧
      Signal.Source r.system.inner p (r.observation.projectionEntropy p) ∧
      r.Closing) :
    r.IntervalFormula p := by
  apply r.enclosed_dimension e compact inter inv moves p hp
  intro thin
  obtain ⟨sampling,sites,close⟩ := inputs thin
  refine ⟨sampling,?_,close⟩
  intro L pos
  obtain ⟨err,limit,tables⟩ := sites.ordinary L pos
  refine ⟨err,limit,?_⟩
  filter_upwards [tables] with n table
  obtain ⟨P,acc,cost⟩ := table
  refine ⟨P,?_,cost⟩
  intro w v same x hx
  exact (r.system.close _ _ _ (period_pos _).le).mp (acc w v same) x (r.contains hx)

end CutOverlaps.Components.Realized
