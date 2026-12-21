import EntropyIncrements.Countable.Product
import EntropyIncrements.Heat.Projection

/-!
# Uniform control of a finite Gaussian mixture under enlargement of its support

Write `p` for the mass of the retained labels and `F` for the normalized
information curve. The quantity `p * (F + 3/2 - log p)` is the integral of
`z * (1 - log z)` evaluated at the unnormalized mixture of Gaussian bells,
with the common Gaussian prefactor outside. On `[0,1]` this function is
increasing. Each label's share of the integral decreases when more labels
are retained. Together these facts give bounds independent of time.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset

namespace EntropyIncrements.Gauss

variable {Ω : Type*}

/-- A renormalization that is monotone under inclusion of finite cuts. -/
def adjustedCurve (w Y : Ω → ℝ) (s : Finset Ω) (t : ℝ) : ℝ :=
  (∑ i ∈ s, w i) * (curve (cutWeight w s) (fun i => Y i.1) t +
    (3 / 2 - log (∑ i ∈ s, w i)))

private def rawMix (w Y : Ω → ℝ) (s : Finset Ω) (t x : ℝ) : ℝ :=
  ∑ i ∈ s, w i * bell (x - exp t * Y i)

private def labelCost (w Y : Ω → ℝ) (s : Finset Ω) (t : ℝ) (i : Ω) (g : ℝ) : ℝ :=
  1 - log (rawMix w Y s t (g + exp t * Y i))

private theorem atomCost_integrable (x : ℝ) :
    Integrable (fun g : ℝ => g^2 / 2 + (1 - log x)) std :=
  (std_mem.integrable_sq.div_const 2).add (integrable_const _)

private theorem integral_atomCost (x : ℝ) :
    (∫ g : ℝ, g^2 / 2 + (1 - log x) ∂std) = 3 / 2 - log x := by
  rw [integral_add (std_mem.integrable_sq.div_const 2) (integrable_const _),
    integral_div, std_sq]
  simp only [integral_const, probReal_univ, one_smul]
  ring

variable (w Y : Ω → ℝ)

private theorem mix_cutWeight (s : Finset Ω) (t x : ℝ) :
    mix (cutWeight w s) (fun i => Y i.1) t x = rawMix w Y s t x / (∑ i ∈ s, w i) := by
  unfold mix cutWeight rawMix
  simp only [div_mul_eq_mul_div, ← sum_div]
  rw [sum_coe_sort s (fun i => w i * bell (x - exp t * Y i))]

variable (hw : ∀ i, 0 < w i) (hw1 : HasSum w 1)
include hw

private theorem rawMix_pos {s : Finset Ω} (hs : s.Nonempty) (t x : ℝ) :
    0 < rawMix w Y s t x :=
  sum_pos (fun i _ => mul_pos (hw i) (bell_pos _)) hs

private theorem rawMix_mono {s b : Finset Ω} (hsb : s ⊆ b) (t x : ℝ) :
    rawMix w Y s t x ≤ rawMix w Y b t x :=
  sum_le_sum_of_subset_of_nonneg hsb (fun i _ _ => (mul_pos (hw i) (bell_pos _)).le)

include hw1 in
private theorem rawMix_le_one (s : Finset Ω) (t x : ℝ) :
    rawMix w Y s t x ≤ 1 :=
  (sum_le_sum (fun i _ => mul_le_of_le_one_right (hw i).le
    (bell_le_one (x - exp t * Y i)))).trans (sum_le_hasSum s (fun i _ => (hw i).le) hw1)

private theorem labelCost_eq (s : Finset Ω) (t : ℝ) (i : ↥s) :
    labelCost w Y s t i.1 =
      fun g => info (cutWeight w s) (fun j => Y j.1) i t g +
        (g^2 / 2 + (1 - log (∑ j ∈ s, w j))) := by
  have hs : s.Nonempty := ⟨i.1, i.2⟩
  have hp := sum_pos (fun j _ => hw j) hs
  funext g
  have hm := rawMix_pos w Y hw hs t (g + exp t * Y i.1)
  unfold labelCost info
  rw [mix_cutWeight, log_div (bell_pos g).ne' (div_pos hm hp).ne', log_div hm.ne' hp.ne']
  unfold bell
  rw [log_exp]
  ring

private theorem labelCost_integrable (s : Finset Ω) (t : ℝ) {i : Ω} (hi : i ∈ s) :
    Integrable (labelCost w Y s t i) std := by
  rw [labelCost_eq w Y hw s t ⟨i, hi⟩]
  exact (info_integrable _ _ (cutWeight_pos hw s) (cutWeight_sum hw ⟨i, hi⟩) _ t).add
    (atomCost_integrable _)

private theorem integral_labelCost (s : Finset Ω) (t : ℝ) (i : ↥s) :
    (∫ g, labelCost w Y s t i.1 g ∂std) =
      (∫ g, info (cutWeight w s) (fun j => Y j.1) i t g ∂std) +
        (3 / 2 - log (∑ j ∈ s, w j)) := by
  rw [labelCost_eq w Y hw s t i]
  have h := info_integrable (cutWeight w s) (fun j => Y j.1) (cutWeight_pos hw s)
    (cutWeight_sum hw ⟨i.1, i.2⟩) i t
  rw [integral_add h (atomCost_integrable _), integral_atomCost]

private theorem adjustedCurve_eq_sum {s : Finset Ω} (hs : s.Nonempty) (t : ℝ) :
    adjustedCurve w Y s t = ∑ i ∈ s, w i * ∫ g, labelCost w Y s t i g ∂std := by
  have hp := sum_pos (fun j _ => hw j) hs
  rw [← sum_coe_sort s (fun i => w i * ∫ g, labelCost w Y s t i g ∂std)]
  simp_rw [integral_labelCost w Y hw s t]
  unfold adjustedCurve
  change (∑ i ∈ s, w i) * ((∑ i : ↥s, cutWeight w s i *
    ∫ g, info (cutWeight w s) (fun j => Y j.1) i t g ∂std) + _) = _
  simp only [mul_add, sum_add_distrib]
  congr 1
  · rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, cutWeight, mul_div_cancel₀ _ hp.ne']
  · rw [← sum_mul, sum_coe_sort]

private theorem labelCost_le {s : Finset Ω} {i : Ω} (hi : i ∈ s) (t : ℝ) :
    (∫ g, labelCost w Y s t i g ∂std) ≤ 3 / 2 - log (w i) := by
  rw [← integral_atomCost (w i)]
  refine integral_mono (labelCost_integrable w Y hw s t hi) (atomCost_integrable _) fun g => ?_
  have h : w i * bell g ≤ rawMix w Y s t (g + exp t * Y i) := by
    have h' := single_le_sum
      (f := fun j => w j * bell (g + exp t * Y i - exp t * Y j))
      (fun j _ => (mul_pos (hw j) (bell_pos _)).le) hi
    simpa only [rawMix, add_sub_cancel_right] using h'
  have hlog := log_le_log (mul_pos (hw i) (bell_pos g)) h
  rw [log_mul (hw i).ne' (bell_pos g).ne', bell, log_exp] at hlog
  unfold labelCost
  linarith only [hlog]

/-- Each label contributes at most its entropy cost plus a fixed multiple
of its mass, uniformly over all signal values and times. -/
theorem adjustedCurve_le {s : Finset Ω} (hs : s.Nonempty) (t : ℝ) :
    adjustedCurve w Y s t ≤ ∑ i ∈ s, w i * (3 / 2 - log (w i)) := by
  rw [adjustedCurve_eq_sum w Y hw hs]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (labelCost_le w Y hw hi t) (hw i).le

/-- On the common labels the individual costs can only decrease.
The excess is bounded by the costs of the new labels. -/
theorem adjustedCurve_sub_le {s b : Finset Ω} (hs : s.Nonempty) (hsb : s ⊆ b) (t : ℝ) :
    adjustedCurve w Y b t - adjustedCurve w Y s t ≤
      (∑ i ∈ b, w i * (3 / 2 - log (w i))) - ∑ i ∈ s, w i * (3 / 2 - log (w i)) := by
  let residual := fun (a : Finset Ω) i =>
    w i * (3 / 2 - log (w i)) - w i * ∫ g, labelCost w Y a t i g ∂std
  have hr : (∑ i ∈ s, residual s i) ≤ ∑ i ∈ b, residual b i := by
    calc
      _ ≤ ∑ i ∈ s, residual b i := by
        refine sum_le_sum fun i hi => sub_le_sub_left (mul_le_mul_of_nonneg_left ?_ (hw i).le) _
        refine integral_mono (labelCost_integrable w Y hw b t (hsb hi))
          (labelCost_integrable w Y hw s t hi) fun g => ?_
        exact sub_le_sub_left (log_le_log (rawMix_pos w Y hw hs _ _)
          (rawMix_mono w Y hw hsb _ _)) 1
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsb fun i hi _ =>
        sub_nonneg.mpr (mul_le_mul_of_nonneg_left (labelCost_le w Y hw hi t) (hw i).le)
  simp only [residual, sum_sub_distrib] at hr
  rw [adjustedCurve_eq_sum w Y hw (hs.mono hsb), adjustedCurve_eq_sum w Y hw hs]
  linarith only [hr]

private def costDensity (w Y : Ω → ℝ) (s : Finset Ω) (t x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * (rawMix w Y s t x * (1 - log (rawMix w Y s t x)))

private theorem adjustedCurve_eq_integral {s : Finset Ω} (hs : s.Nonempty) (t : ℝ) :
    adjustedCurve w Y s t = ∫ x, costDensity w Y s t x := by
  rw [adjustedCurve_eq_sum w Y hw hs,
    ← sum_coe_sort s (fun i => w i * ∫ g, labelCost w Y s t i g ∂std)]
  have he := integral_observation (fun i : ↥s => w i.1) (fun i => exp t * Y i.1)
    (fun i => labelCost w Y s t i.1) (fun i => labelCost_integrable w Y hw s t i.2)
  rw [he]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [costDensity, labelCost, sub_add_cancel, ← sum_mul]
  rw [sum_coe_sort s (fun i => w i * bell (x - exp t * Y i))]
  rfl

omit hw in
private theorem cost_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    a * (1 - log a) ≤ b * (1 - log b) := by
  have hpos := ha.trans_le hab
  have hlog := log_le_sub_one_of_pos (div_pos hpos ha)
  rw [log_div hpos.ne' ha.ne'] at hlog
  have h := mul_le_mul_of_nonneg_left hlog ha.le
  rw [mul_sub a (b / a) 1, mul_div_cancel₀ _ ha.ne'] at h
  have h' := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab) (log_nonpos hpos.le hb)
  linarith only [h, h']

include hw1

theorem adjustedCurve_pos {s : Finset Ω} (hs : s.Nonempty) (t : ℝ) :
    0 < adjustedCurve w Y s t := by
  rw [adjustedCurve_eq_sum w Y hw hs]
  refine sum_pos (fun i hi => mul_pos (hw i) ?_) hs
  refine lt_of_lt_of_le (show 0 < ∫ _ : ℝ, (1 : ℝ) ∂std by simp) ?_
  refine integral_mono (integrable_const _) (labelCost_integrable w Y hw s t hi) fun g => ?_
  have h := log_nonpos (rawMix_pos w Y hw hs t (g + exp t * Y i)).le
    (rawMix_le_one w Y hw hw1 s _ _)
  unfold labelCost
  linarith only [h]

private theorem costDensity_integrable {s : Finset Ω} (hs : s.Nonempty) (t : ℝ) :
    Integrable (costDensity w Y s t) := by
  have h := adjustedCurve_pos w Y hw hw1 hs t
  rw [adjustedCurve_eq_integral w Y hw hs] at h
  by_contra hbad
  exact h.ne' (integral_undef hbad)

/-- The integral increases because the unnormalized density increases
pointwise and stays in the interval where the scalar cost is increasing. -/
theorem adjustedCurve_mono {s b : Finset Ω} (hs : s.Nonempty) (hsb : s ⊆ b) (t : ℝ) :
    adjustedCurve w Y s t ≤ adjustedCurve w Y b t := by
  rw [adjustedCurve_eq_integral w Y hw hs, adjustedCurve_eq_integral w Y hw (hs.mono hsb)]
  refine integral_mono (costDensity_integrable w Y hw hw1 hs t)
    (costDensity_integrable w Y hw hw1 (hs.mono hsb) t) fun x => ?_
  exact mul_le_mul_of_nonneg_left (cost_mono (rawMix_pos w Y hw hs t x)
    (rawMix_mono w Y hw hsb t x) (rawMix_le_one w Y hw hw1 b t x))
    (inv_nonneg.mpr (Real.sqrt_nonneg _))

end EntropyIncrements.Gauss
