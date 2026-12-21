import CutOverlaps.DifferenceWitness

/-! Strict distance decrease on the larger compact set forces
strict derivative contraction on the inner one. The maximum
of the displacement on a closed disk is strictly below its
radius. -/

noncomputable section
open Set Metric
namespace CutOverlaps.Components.RegularSystem

variable {A : Type*} {g : A → ℂ → ℂ} {I J : Set ℂ}
    (r : RegularSystem g I J)

include r

theorem strict_derivative (compact : IsCompact I) (a : A) (x : ℂ) (hx : x ∈ I) :
    ‖deriv (g a) x‖ < 1 := by
  obtain ⟨d,pos,_,inside⟩ := Amplitude.uniform_ball compact r.inside
  have sub := inside x hx
  have diff : DifferentiableOn ℂ (g a) (ball x d) := by
    intro y hy
    obtain ⟨_,_,h⟩ := r.regular a y (sub (ball_subset_closedBall hy))
    exact h.hasDerivAt.differentiableAt.differentiableWithinAt
  have cont : ContinuousOn (fun z => dist (g a z) (g a x)) (closedBall x d) :=
    by
      simp only [dist_eq_norm]
      exact (((r.continuous a).mono sub).sub continuousOn_const).norm
  obtain ⟨y,hy,high⟩ := (isCompact_closedBall x d).exists_isMaxOn
    ⟨x,mem_closedBall_self pos.le⟩ cont
  have low : dist (g a y) (g a x) < d := by
    by_cases eq : y = x
    · simpa [eq] using pos
    exact (r.strict a y (sub hy) x (r.sub hx) eq).trans_le (mem_closedBall.mp hy)
  have maps : MapsTo (g a) (ball x d) (closedBall (g a x) (dist (g a y) (g a x))) :=
    fun _ hz => mem_closedBall.mpr (high (ball_subset_closedBall hz))
  exact (Complex.norm_deriv_le_div_of_mapsTo_ball diff maps pos).trans_lt
    ((div_lt_one pos).mpr low)

theorem distortion [Fintype A] (compact : IsCompact I) : Nonempty (Distortion.Data g I) := by
  have inv (a : A) : MapsTo (g a) I I := fun _ h => r.forward a (r.sub h)
  have hol (a : A) : AnalyticOnNhd ℂ (g a) I := by
    have diff : DifferentiableOn ℂ (g a) (interior J) := by
      intro x hx
      obtain ⟨_,_,d⟩ := r.regular a x (interior_subset hx)
      exact d.hasDerivAt.differentiableAt.differentiableWithinAt
    exact (diff.analyticOnNhd isOpen_interior).mono r.inside
  exact Distortion.analytic r compact r.sub inv hol (r.strict_derivative compact)

end CutOverlaps.Components.RegularSystem
