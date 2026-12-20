import SparseReturns.Bounds
import SparseReturns.Representatives
import SparseReturns.Test

/-!
# The finite-resolution sparse return theorem

A single short multiplier hitting all denominator primes suffices.
Its exponents and the approximating fraction are chosen separately
at every point of the event.
-/

open Real TwoStrips FibreEntropy MeasureTheory

namespace SparseReturns
noncomputable section

variable {T R x y : ℝ} {i j d : ℕ}

/-- A short word reaching one modulo the radical, with a small core. -/
def Accessible (T : ℝ) (d : ℕ) : Prop :=
  ∃ i j : ℕ, StepData d (2^i*3^j) ∧
    max i j ≤ (core d (2^i*3^j))^2 ∧
    log (core d (2^i*3^j)) ≤ T^2/(2000*log d)

theorem passes_of_approximation (hT : 100 ≤ T)
    (hd : T/4 ≤ log d) (hd' : log d ≤ R)
    (hw : Accessible T d) (hy : Exact d y)
    (hx : |x-y| ≤ exp (-5*exp T)) :
    Passes (side T) (resolution T) T R x := by
  obtain ⟨a,b,s,hsize,hF⟩ := hw
  obtain ⟨h,r,hp,hr,hh,hc,hs,hl,hu⟩ := s.reduce (by linarith) hd hF
  let g := 2^a*3^b
  let m := smaller d g h r
  have hm : 0 < m := smaller_pos s.pos _ _ _
  have hm' : m ∣ d := smaller_dvd _ _ _ _
  have hmc : m.Coprime 6 := s.cop.of_dvd_left hm'
  obtain ⟨hk,hf⟩ := bounds_order hp (s.core_large (by linarith)) hc
  have hrep := bound_reps hT hf s.core_pos hl hm
  have ha := bound_index hf ((le_max_left a b).trans hsize)
  have hb := bound_index hf ((le_max_right a b).trans hsize)
  have ha' := bound_rep_square hT ha
  have hb' := bound_rep_square hT hb
  have hz : Exact m ((stride (r*a) (r*b)-1)^h * y) := by
    rw [stride_scaled]
    exact hy.projection s.pos s.act h r
  refine ⟨y,h,r*a,r*b,m,count T,rep ha' hb',
    bound_step_square hT ha hr hs hk, bound_step_square hT hb hr hs hk,
    hm,hmc,hz.integral,?_,rep_injective s hm' hz ha' hb' hrep,
    Nat.le_ceil _,by linarith⟩
  exact within_tolerance hT hk ((Real.log_le_iff_le_exp (by positivity)).mp hu) hx

/-- Adaptive event bound. Neither the fraction nor the step must be selected
by a measurable map. A real lift of the rational point is allowed. -/
theorem adaptive_return {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h₂ : Invariant μ 2) (h₃ : Invariant μ 3)
    (hT : 100 ≤ T) (hR : 0 < R)
    {s : Set ℝ} (hs : MeasurableSet s)
    (h : ∀ x ∈ s, ∃ (d : ℕ) (y : ℝ), T/4 ≤ log d ∧ log d ≤ R ∧
      Accessible T d ∧ Exact d y ∧ |x-y| ≤ exp (-5*exp T)) :
    μ.real s * T^2 ≤ 1536*R*gridEntropy μ (resolution T) := by
  refine sparse_return_test h₂ h₃ (side_pos hT) (by unfold resolution; positivity)
    (by linarith) hR hs ?_
  intro x hx
  obtain ⟨d,y,hd,hd',hw,hy,he⟩ := h x hx
  exact passes_of_approximation hT hd hd' hw hy he

end
end SparseReturns
