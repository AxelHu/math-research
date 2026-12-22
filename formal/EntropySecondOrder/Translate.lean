import EntropySecondOrder.Median
import EntropySecondOrder.Flow

/-!
# Translation bounds from the total variation

The estimates are stated for the deficits, since the score itself need
not be integrable on the line.
-/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology

namespace EntropySecondOrder

variable {k g : ℝ → ℝ} {μ : Measure ℝ} [SFinite μ]

theorem shift_integrable (hc : Continuous k) (hk : Integrable k μ)
    (gc : Continuous g) (hg : Integrable g) :
    Integrable (Function.uncurry fun t u => k u * g (t+u)) (volume.prod μ) := by
  have cont : Continuous (Function.uncurry fun t u => k u * g (t+u)) :=
    (hc.comp continuous_snd).mul (gc.comp (continuous_fst.add continuous_snd))
  apply (integrable_prod_iff' cont.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall (fun u => (hg.comp_add_right u).const_mul (k u)),?_⟩
  apply (hk.norm.mul_const (∫ t, ‖g t‖)).congr
  filter_upwards with u
  dsimp only [Function.uncurry]
  simp_rw [norm_mul, integral_const_mul]
  rw [integral_add_right_eq_self (fun t => ‖g t‖)]

theorem shift_mass (hc : Continuous k) (hk : Integrable k μ)
    (gc : Continuous g) (hg : Integrable g) :
    (∫ t, ∫ u, k u * g (t+u) ∂μ) = (∫ u, k u ∂μ) * ∫ t, g t := by
  rw [integral_integral_swap (shift_integrable hc hk gc hg)]
  simp_rw [integral_const_mul, integral_add_right_eq_self g]
  exact integral_mul_const _ _

private theorem translation_aux {f d : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (d t) t)
    (hi : Integrable d) (cd : Continuous d) (hf : Integrable f)
    {a b : ℝ} (hab : a ≤ b) :
    ∫ t, |f (t+a) - f (t+b)| ≤ (b-a) * ∫ t, |d t| := by
  have h₁ : Integrable (fun t => |f (t+a) - f (t+b)|) :=
    ((hf.comp_add_right a).sub (hf.comp_add_right b)).abs
  have h₂ : Integrable (fun _t : ℝ => (1:ℝ)) (volume.restrict (Ioc a b)) :=
    (continuous_const.integrableOn_Ioc (μ := volume))
  have him := (shift_integrable continuous_const h₂ cd.abs hi.abs).integral_prod_left
  have hm := shift_mass continuous_const h₂ cd.abs hi.abs
  refine le_trans (integral_mono h₁ him ?_) (hm.le.trans ?_)
  swap
  · simp [Real.volume_real_Ioc_of_le hab]
  intro t
  change |f (t+a) - f (t+b)| ≤ ∫ u in Ioc a b, 1 * |d (t+u)|
  have hsub : (∫ u in a..b, d (t+u)) = f (t+b) - f (t+a) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => f (t+u)) _
      ((cd.comp (continuous_const.add continuous_id')).intervalIntegrable _ _)
    intro u _
    simpa only [Function.comp_def,mul_one] using
      (hd (t+u)).comp u ((hasDerivAt_id' u).const_add t)
  rw [abs_sub_comm, ← hsub, intervalIntegral.integral_of_le hab]
  simpa only [Real.norm_eq_abs,one_mul] using
    (norm_integral_le_integral_norm (μ := volume.restrict (Ioc a b)) (fun u => d (t+u)))

theorem translation {f d : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (d t) t)
    (hi : Integrable d) (cd : Continuous d) (hf : Integrable f) (a b : ℝ) :
    ∫ t, |f (t+a) - f (t+b)| ≤ |a-b| * ∫ t, |d t| := by
  rcases le_total a b with hab|hab
  · rw [abs_sub_comm a b,abs_of_nonneg (sub_nonneg.mpr hab)]
    exact translation_aux hd hi cd hf hab
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    simp_rw [abs_sub_comm (f (_+a)) (f (_+b))]
    exact translation_aux hd hi cd hf hab

end EntropySecondOrder
