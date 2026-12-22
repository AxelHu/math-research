import EntropySubgroups.Circle.Observation
import EntropySubgroups.Heat.Mixture

/-!
# Projection onto the wrapped observation

The same real representative can be used before and after changes by an integer.
The score is the conditional mean of the negative standard noise.
-/

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real
open EntropyIncrements.Gauss
namespace EntropySubgroups.Circle
open Heat

open Correlated
variable {Ω : Type*} [Fintype Ω]

def signalScore (w Y : Ω → ℝ) (t : ℝ) (i : Ω) (g : ℝ) :=
  c w Y t (obs t (Y i) g)

variable (w Y : Ω → ℝ) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
include hw hs

theorem signal_mem (t : ℝ) (i : Ω) : MemLp (signalScore w Y t i) 2 std :=
  test_mem (c_continuous w Y hw hs t) (c_periodic w Y t)
    (g := obs t (Y i)) (by unfold obs; fun_prop)

theorem projected {F : ℝ → ℝ} (hc : Continuous F) (hp : Function.Periodic F 1)
    (t : ℝ) :
    (∑ i, w i * ∫ g, F (obs t (Y i) g) * signalScore w Y t i g ∂std) =
      -∑ i, w i * ∫ g, F (obs t (Y i) g) * g ∂std := by
  have h := test_p w Y (hc.mul (c_continuous w Y hw hs t)) (hp.mul (c_periodic w Y t)) t
  have he := test_p₁ w Y hc hp t
  simp only [mul_neg, integral_neg, sum_neg_distrib] at he
  rw [he]
  unfold signalScore
  refine h.trans (intervalIntegral.integral_congr ?_)
  intro x _
  simp only [Pi.mul_apply]
  rw [← c_mul_p w Y hw hs t x]
  ring

theorem score_noise (t : ℝ) :
    (∑ i, w i * ∫ g, signalScore w Y t i g * g ∂std) = -J w Y t := by
  have h := projected w Y hw hs (c_continuous w Y hw hs t) (c_periodic w Y t) t
  have e := test_p w Y ((c_continuous w Y hw hs t).pow 2)
    ((c_periodic w Y t).comp (fun x => x^2)) t
  simp only [sq, signalScore] at h e
  unfold signalScore J
  simp only [sq]
  rw [← e, h, neg_neg]

theorem signal_energy (t : ℝ) : energy w (signalScore w Y t) = J w Y t := by
  exact test_p w Y ((c_continuous w Y hw hs t).pow 2)
    ((c_periodic w Y t).comp (fun x => x^2)) t

theorem avg_zero (t : ℝ) : (∫ g, avg w (signalScore w Y t) g ∂std) = 0 := by
  rw [integral_avg w (fun i => (signal_mem w Y hw hs t i).integrable (by norm_num))]
  simpa [std_id] using projected w Y hw hs (F := fun _ => 1) continuous_const (fun _ => rfl) t

theorem avg_noise (t : ℝ) : mom (avg w (signalScore w Y t)) = -J w Y t := by
  rw [avg_mom w (signal_mem w Y hw hs t)]
  exact score_noise w Y hw hs t

theorem J_unit (t : ℝ) : J w Y t ∈ Set.Icc (0:ℝ) 1 := by
  have hsq := signal_energy w Y hw hs t
  have hx : (∑ i, w i * (∫ g, (signalScore w Y t i g + g)^2 ∂std)) =
      J w Y t - 2*J w Y t + 1 := by
    have h (i : Ω) : (∫ g, (signalScore w Y t i g + g)^2 ∂std) =
        norm2 (signalScore w Y t i) + 2 * (∫ g, signalScore w Y t i g * g ∂std) + 1 := by
      have hi := signal_mem w Y hw hs t i
      have hj := (hi.integrable_mul std_mem).const_mul (2:ℝ)
      simp only [Pi.mul_apply] at hj
      simp_rw [add_sq, mul_assoc]
      have hl : Integrable (fun g => signalScore w Y t i g ^ 2 +
          2 * (signalScore w Y t i g * g)) std := hi.integrable_sq.add hj
      rw [integral_add hl std_mem.integrable_sq,
        integral_add hi.integrable_sq hj, integral_const_mul, std_sq]
      rfl
    simp_rw [h, mul_add, mul_one, mul_left_comm (w _) 2]
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, score_noise w Y hw hs, hs]
    change energy w (signalScore w Y t) + _ + _ = _
    rw [hsq]
    ring
  constructor
  · rw [← hsq]
    exact sum_nonneg fun i _ => mul_nonneg (hw i).le (norm2_nonneg _)
  · have hn : 0 ≤ J w Y t - 2*J w Y t + 1 := by
      rw [← hx]
      exact sum_nonneg fun i _ => mul_nonneg (hw i).le (integral_nonneg fun _ => sq_nonneg _)
    linarith

end EntropySubgroups.Circle
