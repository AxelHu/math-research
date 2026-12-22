import EntropySubgroups.Circle.Decoder

/-!
# Entropy along a convolution

For each value of the first input, compare the translated second-input
density to the output density. The average of the log ratios is the
entropy increment. This calculation also proves monotonicity.
-/

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real
open EntropyIncrements.Gauss
namespace EntropySubgroups.Circle
open Heat

variable {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]

def pairWeight (w : Ω → ℝ) (v : Ξ → ℝ) (a : Ω × Ξ) : ℝ := w a.1 * v a.2

def plus (U : Ω → ℝ) (V : Ξ → ℝ) (a : Ω × Ξ) : ℝ := U a.1 + V a.2

omit [Fintype Ω] [Fintype Ξ] in
theorem pair_pos {w : Ω → ℝ} {v : Ξ → ℝ}
    (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i) : ∀ a, 0 < pairWeight w v a :=
  fun a => mul_pos (hw a.1) (hv a.2)

theorem pair_sum {w : Ω → ℝ} {v : Ξ → ℝ}
    (hs : ∑ i, w i = 1) (ht : ∑ i, v i = 1) : ∑ a, pairWeight w v a = 1 := by
  simp only [pairWeight, Fintype.sum_prod_type, ← mul_sum, ht, mul_one, hs]

def translate (V : Ξ → ℝ) (u : ℝ) (j : Ξ) := u + V j

theorem h_translate' (v V : Ξ → ℝ) (t u : ℝ) :
    h v (translate V u) t = h v V t := by
  simpa only [sub_neg_eq_add, add_comm _ u, translate] using h_translate v V t (-u)

theorem p_plus (w U : Ω → ℝ) (v V : Ξ → ℝ) (t x : ℝ) :
    p (pairWeight w v) (plus U V) t x = ∑ i, w i * p v (translate V (U i)) t x := by
  simp only [p, Fintype.sum_prod_type, pairWeight, plus, translate, mul_assoc, mul_sum]

theorem h_swap (w U : Ω → ℝ) (v V : Ξ → ℝ) (t : ℝ) :
    h (pairWeight w v) (plus U V) t = h (pairWeight v w) (plus V U) t := by
  have he : p (pairWeight w v) (plus U V) t = p (pairWeight v w) (plus V U) t := by
    funext x
    simp only [p, Fintype.sum_prod_type, pairWeight, plus]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [mul_comm (w i),add_comm (U i)]
  rw [h, h, he]

theorem log_average {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g)
    (pf : ∀ x, 0 < f x) (pg : ∀ x, 0 < g x)
    (if' : (∫ x in (0:ℝ)..1, f x) = 1) (ig : (∫ x in (0:ℝ)..1, g x) = 1) :
    0 ≤ ∫ x in (0:ℝ)..1, f x * log (f x / g x) := by
  have ht : Continuous (fun x => f x * log (f x / g x)) :=
    cf.mul ((cf.div cg (fun x => (pg x).ne')).log
      (fun x => (div_pos (pf x) (pg x)).ne'))
  have hs : IntervalIntegrable (fun x => f x - g x) volume 0 1 :=
    (cf.sub cg).intervalIntegrable _ _
  have h : (∫ x in (0:ℝ)..1, f x - g x) ≤ ∫ x in (0:ℝ)..1, f x * log (f x / g x) := by
    refine intervalIntegral.integral_mono zero_le_one hs (ht.intervalIntegrable _ _) fun x => ?_
    have hz := mul_le_mul_of_nonneg_right
      (log_le_sub_one_of_pos (div_pos (pg x) (pf x))) (pf x).le
    rw [sub_mul _ (1:ℝ), div_mul_cancel₀ _ (pf x).ne',
      log_div (pg x).ne' (pf x).ne'] at hz
    rw [log_div (pf x).ne' (pg x).ne']
    linarith only [hz]
  rwa [intervalIntegral.integral_sub (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _),
    if', ig, sub_self] at h

variable (w : Ω → ℝ) (v : Ξ → ℝ) (U : Ω → ℝ) (V : Ξ → ℝ)

def ratio (t : ℝ) (i : Ω) (x : ℝ) :=
  p v (translate V (U i)) t x / p (pairWeight w v) (plus U V) t x

variable (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
  (hv : ∀ i, 0 < v i) (ht : ∑ i, v i = 1)
include hw hs hv ht

theorem ratio_pos (t : ℝ) (i : Ω) (x : ℝ) : 0 < ratio w v U V t i x :=
  div_pos (p_pos v _ hv ht _ x)
    (p_pos _ _ (pair_pos hw hv) (pair_sum hs ht) _ x)

theorem ratio_cont (t : ℝ) (i : Ω) : Continuous (ratio w v U V t i) :=
  (p_continuous _ _ _).div (p_continuous _ _ _)
    (fun x => (p_pos _ _ (pair_pos hw hv) (pair_sum hs ht) _ x).ne')

theorem ratio_sum (t x : ℝ) : (∑ i, w i * ratio w v U V t i x) = 1 := by
  simp only [ratio, ← mul_div_assoc, ← sum_div, ← p_plus]
  exact div_self (p_pos _ _ (pair_pos hw hv) (pair_sum hs ht) _ x).ne'

theorem ratio_entropy (t : ℝ) :
    (∑ i, w i * ∑ j, v j * eval t (U i + V j) (fun x => log (ratio w v U V t i x))) =
    h (pairWeight w v) (plus U V) t - h v V t := by
  let P := p (pairWeight w v) (plus U V) t
  have cp : Continuous P := p_continuous _ _ _
  have pp : ∀ x, 0 < P x := p_pos _ _ (pair_pos hw hv) (pair_sum hs ht) t
  have he (i : Ω) :
      (∑ j, v j * eval t (U i + V j) (fun x => log (ratio w v U V t i x))) =
        -h v V t - ∑ j, v j * eval t (U i + V j) (fun x => log (P x)) := by
    have hl := log_mixture v (translate V (U i)) hv ht t
    rw [h_translate'] at hl
    rw [← hl, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_sub]
    have hx (x : ℝ) : log (ratio w v U V t i x) =
        log (p v (translate V (U i)) t x) - log (P x) :=
      log_div (p_pos v _ hv ht t x).ne' (pp x).ne'
    simp only [hx, translate]
    exact congrArg (v j * ·) (eval_sub
        ((p_continuous v _ t).log fun x => (p_pos v _ hv ht t x).ne')
        (cp.log fun x => (pp x).ne') t _)
  simp only [he, mul_sub, sum_sub_distrib, ← sum_mul, hs, one_mul]
  have hl := log_mixture (pairWeight w v) (plus U V) (pair_pos hw hv) (pair_sum hs ht) t
  simp only [Fintype.sum_prod_type, pairWeight, plus, mul_assoc, ← mul_sum] at hl
  unfold P
  linarith only [hl]

theorem h_plus_ge (t : ℝ) : h v V t ≤ h (pairWeight w v) (plus U V) t := by
  rw [← sub_nonneg, ← ratio_entropy w v U V hw hs hv ht]
  refine sum_nonneg fun i _ => mul_nonneg (hw i).le ?_
  have hc := (ratio_cont w v U V hw hs hv ht t i).log
    (fun x => (ratio_pos w v U V hw hs hv ht t i x).ne')
  change 0 ≤ ∑ j, v j * eval t (translate V (U i) j) (fun x => log (ratio w v U V t i x))
  rw [eval_mixture v (translate V (U i)) hc]
  exact log_average (p_continuous _ _ _) (p_continuous _ _ _)
    (p_pos v _ hv ht t) (p_pos _ _ (pair_pos hw hv) (pair_sum hs ht) t)
    (integral_p _ _ ht t) (integral_p _ _ (pair_sum hs ht) t)

end EntropySubgroups.Circle
