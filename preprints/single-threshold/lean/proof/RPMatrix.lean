import RPReading
import LatticeRead.Application

/-! # From full-rank critical matrices to uniform recovery at a single threshold -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace LatticeRead.RightPhase

section Application

open FlagRecovery.Barrier Heights Slices Recovery
open RowWalk Address Matrix
open Metric Projection Irreducible
variable {r : ℕ} {L : Type*} [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {p : Measure L} [IsProbabilityMeasure p] {A : L → InvertibleMatrix (Fin r)}
    {h : ℝ} {m : L → ℤ}
variable [MeasurableSpace (Space (Fin r))] [BorelSpace (Space (Fin r))]
variable {ρ : ℝ} (hρ : 0 ≤ ρ) (hh : ρ < 1/2)
    (hA : ∀ i x, ‖(A i).val.toEuclideanLin x‖ ≤ ρ * ‖x‖)
open BranchLaw
variable (ν : Measure (Space (Fin r))) [ν.IsAddHaarMeasure]
    (H : Arithmetic p A m h) (μ : Measure (L → Space (Fin r))) [μ.IsAddHaarMeasure]

include hρ hh hA H in
set_option maxHeartbeats 520000 in
theorem uniform_recovery :
    ∃ G : (L → Space (Fin r)) → Space (Fin r) → ℝ,
      Measurable (Function.uncurry G) ∧ (∀ b y, 0 ≤ G b y) ∧
      ∀ᵐ b ∂μ, Returns ν (imageLaw p A b) (G b) ∧
        OneLevel ν (imageLaw p A b) (G b) h ∧
        Data (fun i ↦ p.real {i}) m h (total ν (G b) trim) (total ν (G b) high)
          (total ν (G b) keep) ∧
        ∃ (P : Profile ν (G b)) (c k : ℝ → ℝ) (J : (Space (Fin r) → ℝ) → ℝ),
          Strict h (total ν (G b) trim) (superlevel ν (G b)) c k ∧
          TailLaw ν (imageLaw p A b) (G b) h k ∧
          ConstantTerm ν (imageLaw p A b) (G b) c J ∧
          WordLimit p A b m h ρ J ∧
          ∀ x, Tendsto (fun n : ℤ ↦ P.levels (x+n*h)) atTop
            (𝓝 (letI := probability hρ hh hA (p := p) b
                scale (imageLaw p A b) (k x))) := by
  obtain ⟨U,P,he⟩ := prepare hρ hh hA ν H μ
  refine ⟨fun b ↦ field U b (axes r),P.meas _,fun b ↦ field_nn _ _ _,?_⟩
  filter_upwards [he,P.positive (axes r)] with b hb hr
  obtain ⟨D,M⟩ := hb
  haveI := probability hρ hh hA (p := p) b
  have g := picture hρ hh hA ν H μ P b
  have hu := cancellation g D M
  have ho := M.outcome
  have eq : total ν (field U b (axes r)) high = superlevel ν (field U b (axes r)) :=
    funext D.profile.strict_mass
  rw [eq] at ho
  exact ⟨hr.2,one_level g D M,M,D.profile,_,_,_,ho,hu,real_time g D M,
    actual hρ hh hA H b g,hu.weak D.profile ho H.span⟩

end Application


end LatticeRead.RightPhase
end
