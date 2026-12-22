import EntropySecondOrder.Signal
import EntropyIncrements.Heat.MomentRates

/-!
# Polynomial domination on bounded observation windows

The alphabet is finite at this step. The bounds may depend on the
signal, the time window, and the degree, but never on the noise.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped RealInnerProductSpace Topology
open EntropyIncrements.Gauss EntropyIncrements.Gauss.Chaos

namespace EntropySecondOrder
open Normal Modes

open Polynomial

def Growth (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ T : ℝ, ∃ p : ℝ[X], ∀ t ≤ T, ∀ g, |f t g| ≤ p.eval (-g)

namespace Growth

variable {f h : ℝ → ℝ → ℝ}

theorem const (c : ℝ) : Growth (fun _ _ => c) := by
  intro T
  exact ⟨C |c|,fun _ _ _ => by rw [eval_C]⟩

theorem coordinate : Growth (fun _ g => g) := by
  intro T
  refine ⟨X^2+1,fun t _ g => ?_⟩
  rw [eval_add,eval_one,eval_pow,eval_X,neg_sq]
  nlinarith only [sq_nonneg (|g|-1/2),sq_abs g]

theorem add (hf : Growth f) (hh : Growth h) : Growth (fun t g => f t g + h t g) := by
  intro T
  obtain ⟨p,hp⟩ := hf T
  obtain ⟨q,hq⟩ := hh T
  refine ⟨p+q,fun t ht g => ?_⟩
  rw [eval_add]
  exact (abs_add_le _ _).trans (add_le_add (hp t ht g) (hq t ht g))

theorem sub (hf : Growth f) (hh : Growth h) : Growth (fun t g => f t g - h t g) := by
  intro T
  obtain ⟨p,hp⟩ := hf T
  obtain ⟨q,hq⟩ := hh T
  refine ⟨p+q,fun t ht g => ?_⟩
  rw [eval_add]
  exact (abs_sub _ _).trans (add_le_add (hp t ht g) (hq t ht g))

theorem mul (hf : Growth f) (hh : Growth h) : Growth (fun t g => f t g * h t g) := by
  intro T
  obtain ⟨p,hp⟩ := hf T
  obtain ⟨q,hq⟩ := hh T
  refine ⟨p*q,fun t ht g => ?_⟩
  rw [eval_mul,abs_mul]
  exact mul_le_mul (hp t ht g) (hq t ht g) (abs_nonneg _) ((abs_nonneg _).trans (hp t ht g))

theorem affine (hf : Growth f) (t : ℝ) (hc : Continuous (f t)) (a b : ℝ) :
    MemLp (fun x => f t (a*x+b)) 2 std := by
  obtain ⟨p,hp⟩ := hf t
  apply (polynomial_affine p (-a) (-b)).mono
    (hc.comp (show Continuous (fun x : ℝ => a*x+b) by fun_prop)).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,Real.norm_eq_abs,neg_mul,← neg_add]
  exact (hp t le_rfl _).trans (le_abs_self _)

end Growth

namespace Signal
variable {Ω : Type*} [Fintype Ω] (S : Signal Ω)
open Moving

theorem power_bound (k : ℕ) (t x M : ℝ)
    (hM : ∀ i, |exp t * S.Z i - x| ≤ M) :
    |posteriorPower S.w S.Z k t x| ≤ M^k := by
  apply le_of_mul_le_mul_right _ (mix_pos S.w S.Z S.pos S.total t x)
  rw [← abs_of_pos (mix_pos S.w S.Z S.pos S.total t x)]
  rw [← abs_mul,posteriorPower_mul_mix _ _ S.pos S.total,abs_of_pos
    (mix_pos S.w S.Z S.pos S.total t x)]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [mix,mul_sum]
  apply sum_le_sum
  intro i _
  have hw := mul_pos (S.pos i) (bell_pos (x-exp t*S.Z i))
  rw [abs_mul,abs_of_pos hw,abs_pow,mul_comm (M^k)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hM i) k) hw.le

theorem along_growth (k : ℕ) (i : Ω) : Growth (along S.w S.Z k i) := by
  intro T
  let A := ∑ j, |S.Z j - S.Z i|
  refine ⟨(C (exp T * A) + (X^2+1))^k, fun t ht g => ?_⟩
  rw [eval_pow,eval_add,eval_C,eval_add,eval_pow,eval_X,neg_sq,eval_one]
  apply S.power_bound
  intro j
  have hb : |S.Z j - S.Z i| ≤ A :=
    single_le_sum (f := fun j => |S.Z j - S.Z i|) (fun j _ => abs_nonneg _) (mem_univ j)
  have hg : |g| ≤ g^2+1 := by nlinarith only [sq_nonneg (|g|-1/2),sq_abs g]
  rw [show exp t * S.Z j - (g + exp t * S.Z i) = exp t * (S.Z j-S.Z i) - g by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos (exp_pos _)]
  exact add_le_add (mul_le_mul (exp_le_exp.mpr ht) hb (abs_nonneg _) (exp_pos _).le) hg

end Signal
end EntropySecondOrder
