import ObservedBands.ShiftEnergy.Oscillation

/-! Elementary L² estimates used for both a finite net and the
coordinate derivatives. -/

noncomputable section
namespace ShiftEnergy
open MeasureTheory Real Filter Topology Set Finset

variable {Ω ι : Type*} [MeasurableSpace Ω]

theorem square_sum_le (T : Finset ι) (f : ι → ℝ) :
    (∑ i∈T, f i)^2 ≤ (T.card:ℝ)*∑ i∈T, (f i)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) f

def SquareBound (μ : Measure Ω) (f : Ω → ℝ) (D : ℝ) : Prop :=
  Integrable (fun t => (f t)^2) μ ∧ (∫ t, (f t)^2 ∂μ)≤D

variable {μ : Measure Ω} {D E : ℝ}

theorem square_dominate {f g : Ω → ℝ} (hf : Measurable f)
    (h : ∀ t, (f t)^2 ≤ g t) (hg : Integrable g μ) (he : (∫ t, g t ∂μ)≤D) :
    SquareBound μ f D := by
  refine ⟨hg.mono' (hf.pow_const _).aestronglyMeasurable ?_,
    (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hg
      (Eventually.of_forall h)).trans he⟩
  exact Eventually.of_forall fun t => by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact h t

theorem square_family (T : Finset ι) {g : ι → Ω → ℝ}
    (hm : ∀ i, Measurable (g i)) (hb : ∀ i, SquareBound μ (g i) D) :
    SquareBound μ (fun t => ∑ i∈T, g i t) ((T.card:ℝ)^2*D) := by
  have hi : Integrable (fun t => ∑ i∈T, (g i t)^2) μ :=
    integrable_finset_sum _ fun i _ => (hb i).1
  refine square_dominate (by fun_prop) (fun t => square_sum_le T (fun i => g i t))
    (hi.const_mul (T.card:ℝ)) ?_
  rw [integral_const_mul,integral_finset_sum _ fun i _ => (hb i).1]
  have hh := sum_le_sum (s:=T) fun i _ => (hb i).2
  rw [sum_const,nsmul_eq_mul] at hh
  rw [sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)

theorem square_pair {f g h : Ω → ℝ} {c : ℝ} (hm : Measurable f)
    (hp : ∀ t, 0≤f t) (hu : ∀ t, f t ≤ g t+c*h t)
    (hg : SquareBound μ g D) (hh : SquareBound μ h E) :
    SquareBound μ f (2*D+2*c^2*E) := by
  have hb (t : Ω) : (f t)^2 ≤ 2*(g t)^2 + 2*c^2*(h t)^2 := by
    linarith only [pow_le_pow_left₀ (hp t) (hu t) 2,sq_nonneg (g t-c*h t)]
  have hi := hg.1.const_mul (2:ℝ)
  have hj := hh.1.const_mul (2*c^2)
  refine square_dominate hm hb (hi.add hj) ?_
  rw [integral_add hi hj,integral_const_mul,integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hg.2 (by norm_num))
    (mul_le_mul_of_nonneg_left hh.2 (by positivity))

end ShiftEnergy
