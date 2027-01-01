import ProjectedFamily

noncomputable section
namespace FlagRecovery.Barrier
open Finset

open MeasureTheory

namespace Projection

variable {E F S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    [BorelSpace F] [FiniteDimensional ℝ F] {μ : Measure E} [IsProbabilityMeasure μ]

variable {I : Type*} [Fintype I] {ν : Measure F} [ν.IsAddHaarMeasure]

/-- Transport on actual output measures. The branches may share directions
    and translations. Only the Borel projection is used. -/
def images (P : Chain S I) (hp : ∀ s i, 0 < P.p s i)
    (f : I → E → E) (Q : S → E → F) (hQ : ∀ s, Measurable (Q s))
    (A : S → I → F →ₗ[ℝ] F) (b : S → I → F)
    (hd : ∀ s i, (A s i).det ≠ 0)
    (comm : ∀ s i x, Q s (f i x) = A s i (Q (P.move s i) x) + b s i)
    (inv : ∀ s L, MeasurableSet L → μ.real L = ∑ i, P.p s i * μ.real (f i ⁻¹' L)) :
    Images (P.lift (fun s i => Real.log |(A s i).det| - Real.log (P.p s i)))
      Prod.snd (fun x => μ.map (Q x.1)) ν where
  act := fun s i x => A s.1 i x + b s.1 i
  cont := fun s i => (A s.1 i).continuous_of_finiteDimensional.add continuous_const
  push := fun s => Projection.push P f Q hQ (fun s i x => A s i x + b s i)
    (fun s i => ((A s i).continuous_of_finiteDimensional.add continuous_const).measurable)
    comm inv s.1
  expand := by
    rintro ⟨s,h⟩ i K _
    simp only [Chain.lift, add_sub_cancel_left, Row.affine_volume, Real.exp_sub,
      Real.exp_log (abs_pos.mpr (hd s i)), Real.exp_log (hp s i),
      mul_div_cancel₀ _ (hp s i).ne', le_refl]

/-- The inputs at the original state space are the intertwining maps and
    bounded correctors for the first and second conditional moments.
    All killed estimates, compact covers and limiting measures are derived. -/
theorem singular (P : Chain S I) (hp : ∀ s i, 0 < P.p s i)
    (f : I → E → E) (Q : S → E → F)
    (hQ : ∀ s, Measurable (Q s)) (unit : ∀ s x, ‖Q s x‖ ≤ ‖x‖)
    (A : S → I → F →ₗ[ℝ] F) (b : S → I → F)
    (hd : ∀ s i, (A s i).det ≠ 0)
    (comm : ∀ s i x, Q s (f i x) = A s i (Q (P.move s i) x) + b s i)
    (inv : ∀ s L, MeasurableSet L → μ.real L = ∑ i, P.p s i * μ.real (f i ⁻¹' L))
    (ψ q : S → ℝ) {D J a L : ℝ} (hD : 0 ≤ D) (hJ : 0 ≤ J)
    (hψ : ∀ s, |ψ s| ≤ D) (bq : ∀ s, |q s| ≤ L)
    (g : S → I → ℝ) (hg : ∀ s i, g s i = Real.log |(A s i).det| - Real.log (P.p s i))
    (center : ∀ s, ∑ i, P.p s i * P.increment g ψ s i = 0)
    (bound : ∀ s i, |P.increment g ψ s i| ≤ J)
    (ha : 0 < a) (clock : ∀ s, ∑ i, P.p s i * (P.increment g ψ s i)^2 =
      a * (1 + q s - P.step q s)) (s₀ : S) :
    μ.map (Q s₀) ⟂ₘ ν := by
  have eq : g = (fun s i => Real.log |(A s i).det| - Real.log (P.p s i)) :=
    funext fun s => funext (hg s)
  subst g
  have law := images (ν := ν) P hp f Q hQ A b hd comm inv
  have w := P.lift_walk _ ψ hD hJ hψ center bound
  obtain ⟨m,hm⟩ := P.lift_variance _ ψ w clock ha bq
  letI inst (s : S) : IsProbabilityMeasure (μ.map (Q s)) :=
    Measure.isProbabilityMeasure_map (hQ s).aemeasurable
  apply law.singular w hm ha
  · intro ε he
    obtain ⟨K,hK,h⟩ := tight (μ := μ) Q hQ unit ε he
    exact ⟨K,hK,fun x => h x.1⟩
  · exact fun r => ⟨(s₀,r+1),rfl,show r < r+1 by linarith⟩

end Projection
end FlagRecovery.Barrier
