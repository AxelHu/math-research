import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! Quantitative translation continuity from dyadic approximation and
gradient (or another direct translation) bounds on the smoothed densities.
The triangle argument works for signed integrable functions. -/

noncomputable section
open MeasureTheory Real
open scoped NNReal ENNReal

namespace ConditionalPowers.Translation

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

def l1Difference (ν : Measure E) (g f : E → ℝ) : ℝ := ∫ x, ‖g x-f x‖ ∂ν
def translationError (ν : Measure E) (g : E → ℝ) (h : E) : ℝ := ∫ x, ‖g (x+h)-g x‖ ∂ν

theorem translation_compare (ν : Measure E) [ν.IsAddRightInvariant]
    {g f : E → ℝ} (hg : Integrable g ν) (hf : Integrable f ν) (h : E) :
    translationError ν g h ≤ 2*l1Difference ν g f + translationError ν f h := by
  let error (x : E) : ℝ := ‖g x - f x‖
  let step (x : E) : ℝ := ‖f (x+h)-f x‖
  have he : Integrable error ν := (hg.sub hf).norm
  have ht : Integrable (fun x => error (x+h)) ν := he.comp_add_right h
  have hs : Integrable step ν := ((hf.comp_add_right h).sub hf).norm
  have hg' := ((hg.comp_add_right h).sub hg).norm
  have cmp : (∫ x, ‖g (x+h)-g x‖ ∂ν) ≤ ∫ x, error (x+h)+step x+error x ∂ν := by
    apply integral_mono hg' ((ht.add hs).add he)
    intro x
    dsimp [error,step]
    have id1 : g (x+h)-g x = (g (x+h)-f (x+h))+(f (x+h)-f x)+(f x-g x) := by ring
    rw [id1]
    calc
      _ ≤ ‖g (x+h)-f (x+h)+(f (x+h)-f x)‖+‖f x-g x‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_sub_rev (f x) (g x)]
        simpa only [Real.norm_eq_abs] using
          add_le_add_left (norm_add_le (g (x+h)-f (x+h)) (f (x+h)-f x)) ‖g x-f x‖
  have e₁ := integral_add (ht.add hs) he
  have e₂ := integral_add ht hs
  simp only [Pi.add_apply] at e₁
  rw [e₁,e₂,integral_add_right_eq_self error h] at cmp
  change (∫ x, ‖g (x+h)-g x‖ ∂ν) ≤ 2*(∫ x,error x ∂ν) + ∫ x,step x ∂ν
  linarith

lemma dyadic_between {x : ℝ} (hx : 1≤x) : ∃ n : ℕ, (2:ℝ)^n≤x ∧ x<2^(n+1) := by
  have hlog2 : 0<log 2 := log_pos (by norm_num)
  let T := log x/log 2
  let n := ⌊T⌋₊
  have hT : 0≤T := div_nonneg (log_nonneg hx) hlog2.le
  have low := (le_div_iff₀ hlog2).1 (Nat.floor_le hT)
  have hi := (div_lt_iff₀ hlog2).1 (Nat.lt_floor_add_one T)
  refine ⟨n,?_ ,?_⟩
  · apply (log_le_log_iff (by positivity) (by linarith)).1
    rw [log_pow]
    exact low
  · apply (log_lt_log_iff (by linarith) (by positivity)).1
    simpa only [log_pow,Nat.cast_add,Nat.cast_one] using hi

private lemma l1_global (ν : Measure E) [ν.IsAddRightInvariant] {g : E → ℝ}
    (hg : Integrable g ν) (h : E) : translationError ν g h ≤ 2*(∫ x, ‖g x‖ ∂ν) := by
  unfold translationError
  have comp := hg.comp_add_right h
  calc
    _ ≤ ∫ x, ‖g (x+h)‖+‖g x‖ ∂ν :=
      integral_mono (comp.sub hg).norm (comp.norm.add hg.norm) (fun _ => norm_sub_le ..)
    _ = _ := by rw [integral_add comp.norm hg.norm,integral_add_right_eq_self (fun x => ‖g x‖) h]; ring

/-- The paper splits the dyadic scales at 2^j comparable to ‖h‖^(-1/2).
The explicit exponent is min(c/2,1/2), without taking an unquantified
limit or assuming the original density is differentiable. -/
theorem translation_power (ν : Measure E) [ν.IsAddRightInvariant]
    {g : E → ℝ} (hg : Integrable g ν) (low : ℕ → E → ℝ) (hLow : ∀ n, Integrable (low n) ν)
    {c C D : ℝ} (hc : 0<c) (hC : 0≤C) (hD : 0≤D)
    (tail : ∀ n, l1Difference ν g (low n) ≤ C*((2:ℝ)^n)^(-c))
    (grad : ∀ n h, translationError ν (low n) h ≤ D*(2:ℝ)^n*‖h‖) :
    ∃ C' : ℝ, 0<C' ∧ ∀ h, translationError ν g h ≤ C' * ‖h‖^(min (c/2) (1/2)) := by
  let β := min (c/2) (1/2)
  have hb : 0<β := lt_min (by positivity) (by norm_num)
  let C' := 2*C*2^c+D+2*(∫ x, ‖g x‖ ∂ν)+1
  have hn : 0 ≤ (∫ x, ‖g x‖ ∂ν) := integral_nonneg fun _ => norm_nonneg _
  have hCp : 0<C' := by dsimp [C']; positivity
  refine ⟨C',hCp,fun h => ?_⟩
  rcases eq_or_ne h 0 with rfl|h0
  · simp [translationError]; positivity
  let t := ‖h‖
  have ht : 0<t := norm_pos_iff.mpr h0
  by_cases hsmall : t≤1
  · let R := t^(-(1/2:ℝ))
    have hR : 1≤R := by
      dsimp [R]
      exact one_le_rpow_of_pos_of_le_one_of_nonpos ht hsmall (by norm_num)
    obtain ⟨n,hlo,hhi⟩ := dyadic_between hR
    have h2 : R/2 ≤ (2:ℝ)^n := by rw [pow_succ] at hhi; linarith
    have htail : ((2:ℝ)^n)^(-c) ≤ 2^c*t^(c/2) := by
      calc
        _ ≤ (R/2)^(-c) := rpow_le_rpow_of_nonpos (by linarith) h2 (by linarith)
        _ = _ := by
          rw [div_rpow (by positivity) (by norm_num), ←rpow_mul ht.le, rpow_neg (by norm_num : (0:ℝ)≤2)]
          have e : (-(1/2:ℝ))*(-c)=c/2 := by ring
          rw [e,div_inv_eq_mul,mul_comm]
    have hshift : (2:ℝ)^n*t ≤ t^(1/2:ℝ) := by
      calc
        _ ≤ R*t := mul_le_mul_of_nonneg_right hlo ht.le
        _ = t^(-(1/2:ℝ))*t^(1:ℝ) := by rw [rpow_one]
        _ = _ := by rw [←rpow_add ht]; norm_num
    have ha : t^(c/2) ≤ t^β := rpow_le_rpow_of_exponent_ge ht hsmall (min_le_left _ _)
    have hb' : t^(1/2:ℝ) ≤ t^β := rpow_le_rpow_of_exponent_ge ht hsmall (min_le_right _ _)
    have H := translation_compare ν hg (hLow n) h
    have M : translationError ν g h ≤ (2*C*2^c+D)*t^β := by
      calc
        _ ≤ 2*(C*((2:ℝ)^n)^(-c))+D*(2:ℝ)^n*t := by
          linarith only [H,tail n,grad n h]
        _ ≤ 2*(C*(2^c*t^(c/2)))+D*t^(1/2:ℝ) := by
          rw [mul_assoc D]
          gcongr
        _ ≤ 2*(C*(2^c*t^β))+D*t^β := by gcongr
        _ = _ := by ring
    have eh : 2*C*2^c+D≤C' := by
      unfold C'
      linarith only [hn]
    exact M.trans (mul_le_mul_of_nonneg_right eh (by positivity))
  · have hbig : 1≤t^β := one_le_rpow (le_of_not_ge hsmall) hb.le
    have H : 2*(∫ x, ‖g x‖ ∂ν)≤C' := by
      unfold C'
      have Hn : 0 ≤ 2*C*2^c+D := by positivity
      linarith only [Hn]
    exact (l1_global ν hg h).trans (H.trans (le_mul_of_one_le_right hCp.le hbig))

end ConditionalPowers.Translation
