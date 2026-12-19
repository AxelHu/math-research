import ObservedBands.ShiftEnergy.Uniform

/-! Composition with bounded Lipschitz displacements and complex
amplitudes on another space. No regularity in the outer parameter
is needed to construct the integrable majorant. -/

noncomputable section
namespace ShiftEnergy
open MeasureTheory Real Filter Topology Set Visible
variable {V X Ω : Type*} [NormedAddCommGroup V] [NormedAddCommGroup X]
  [MeasurableSpace Ω] {μ : Measure Ω} {A H D K : ℝ} {S : Set X} {E : Set V}

structure Displacement (S : Set X) (E : Set V) (u : X → V) (K : ℝ) : Prop where
  values : MapsTo u S E
  regular : ∀ x∈S, ∀ y∈S, ‖u x-u y‖≤K*‖x-y‖

theorem composition {f : V → ℂ} {a : X → ℂ} {u : X → V}
    (hf : Amplitude E f H) (ha : Amplitude S a A) (hu : Displacement S E u K)
    (hk : 0≤K) : Amplitude S (fun x => a x*f (u x)) (A*(1+K)*H) := by
  have hh := hf.nonnegative
  have hp := ha.nonnegative
  refine ⟨by positivity,?_,?_⟩
  · intro x hx
    rw [norm_mul]
    have hb := mul_le_mul (ha.bounded x hx) (hf.bounded _ (hu.values hx)) (norm_nonneg _) hp
    exact hb.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hp
      (le_add_of_nonneg_right hk)) hh)
  intro x hx y hy
  have hl := mul_le_mul (ha.regular x hx y hy) (hf.bounded _ (hu.values hx))
    (norm_nonneg _) (mul_nonneg hp (norm_nonneg _))
  have hr := mul_le_mul (ha.bounded y hy)
    ((hf.regular _ (hu.values hx) _ (hu.values hy)).trans
      (mul_le_mul_of_nonneg_left (hu.regular x hx y hy) hh)) (norm_nonneg _) hp
  calc
    ‖a x*f (u x)-a y*f (u y)‖ ≤
        ‖(a x-a y)*f (u x)‖+‖a y*(f (u x)-f (u y))‖ := by
      rw [show a x*f (u x)-a y*f (u y) = (a x-a y)*f (u x)+a y*(f (u x)-f (u y)) by ring]
      exact norm_add_le _ _
    _ ≤ A*‖x-y‖*H + A*(H*(K*‖x-y‖)) := by
      rw [norm_mul,norm_mul]
      exact add_le_add hl hr
    _ = A*(1+K)*H*‖x-y‖ := by ring

theorem SquareBound.scale {f : Ω → ℝ} (hf : SquareBound μ f D) (c : ℝ) :
    SquareBound μ (fun t => c*f t) (c^2*D) := by
  unfold SquareBound
  simp_rw [mul_pow]
  rw [integral_const_mul]
  exact ⟨hf.1.const_mul _,mul_le_mul_of_nonneg_left hf.2 (sq_nonneg _)⟩

theorem constant_amp {c : ℂ} (h : ‖c‖≤1) : Amplitude S (fun _ => c) 1 := by
  refine ⟨zero_le_one,fun _ _ => h,?_⟩
  intro x _ y _
  simp

end ShiftEnergy
