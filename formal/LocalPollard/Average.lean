import LocalPollard.AverageBase

/-! The normalized local costs average to at most the original triangular loss. -/

open MeasureTheory Set
noncomputable section
open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard

variable {A B m : ℝ → ℝ} {r : ℝ}

namespace Average

def shift (r : ℝ) (w : ℝ × ℝ) : ℝ × ℝ := (-(r*w.1), (r/2)*w.2)

theorem translate_meas (hA : Profile A) (hB : Profile B) (hm : Profile m) (r : ℝ) :
    Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      kernel A B m (p.1 + shift r p.2)) := by
  apply (kernel_meas hA hB hm).comp
  unfold shift
  fun_prop

theorem shifted_mem {z w : ℝ × ℝ} (hr : 0 < r)
    (hz : r ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2+r/2 ≤ 1) (hw : w ∈ square) :
    z + shift r w ∈ region := by
  have h₁ : 0 ≤ r*w.1 := mul_nonneg hr.le hw.1.1
  have h₂ : r*w.1 ≤ r := mul_le_of_le_one_right hr.le hw.1.2
  have h₃ : 0 ≤ (r/2)*w.2 := mul_nonneg (half_pos hr).le hw.2.1
  have h₄ : (r/2)*w.2 ≤ r/2 := mul_le_of_le_one_right (half_pos hr).le hw.2.2
  change (z.2 + (r/2)*w.2 ∈ Icc (0 : ℝ) 1) ∧
    z.1 + -(r*w.1) ∈ Icc (0 : ℝ) (z.2 + (r/2)*w.2)
  exact ⟨⟨add_nonneg ((hr.le.trans hz.1).trans hz.2.1) h₃,
    (add_le_add_right h₄ _).trans hz.2.2⟩, by linarith only [h₂,hz.1],
    by linarith only [h₁,h₃,hz.2.1]⟩

/-- The normalized triple is already an average on a square of measure one. -/
theorem translate_eq (hA : Profile A) (hB : Profile B) (hm : Profile m)
    (hr : 0 < r) {z : ℝ × ℝ} (hz : r ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2+r/2 ≤ 1) :
    triple (pre A z.1 r) (mid m z.2 r) (post B (2*z.2-z.1) r) =
      ∫ w in square, kernel A B m (z + shift r w) ∂volume.prod volume := by
  let f := fun w : ℝ × ℝ => pre A z.1 r w.1 * mid m z.2 r w.2 *
    post B (2*z.2-z.1) r (w.1+w.2)
  have hp := pre_band hA z.1 r
  have hq := mid_band hm z.2 r
  have ht := post_profile hB (2*z.2-z.1) r
  have hi : Integrable f (volume.prod volume) := triple_int hp.int hq.int ht
  have hs : ∀ w ∉ square, f w = 0 := by
    intro w hw
    by_cases hx : w.1 ∈ Icc (0 : ℝ) 1
    · have hy : w.2 ∉ Icc (0 : ℝ) 1 := fun h => hw ⟨hx,h⟩
      simp only [f, hq.out _ hy, mul_zero, zero_mul]
    · simp only [f, hp.out _ hx, zero_mul]
  calc
    _ = ∫ w, f w ∂volume.prod volume := (integral_prod f hi).symm
    _ = ∫ w in square, f w ∂volume.prod volume :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hs).symm
    _ = _ := by
      refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) ?_
      intro w hw
      change f w = kernel A B m (z + shift r w)
      rw [kernel, indicator_of_mem (shifted_mem hr hz hw)]
      simp only [f, pre, mid, post, indicator_of_mem hw.1, indicator_of_mem hw.2,
        shift, Prod.fst_add, Prod.snd_add, ← sub_eq_add_neg]
      rw [show 2*z.2-z.1+r*(w.1+w.2) =
        2*(z.2+(r/2)*w.2)-(z.1-r*w.1) by ring]

theorem translate_int (hA : Profile A) (hB : Profile B) (hm : Profile m)
    (r : ℝ) (z : ℝ × ℝ) :
    IntegrableOn (fun w => kernel A B m (z + shift r w)) square (volume.prod volume) := by
  have hg : Measurable (fun w => kernel A B m (z + shift r w)) :=
    (translate_meas hA hB hm r).comp (measurable_const.prodMk measurable_id)
  exact IntegrableOn.of_bound (by rw [square_mass]; simp) hg.aestronglyMeasurable 1
    (ae_of_all _ fun _ => kernel_bound hA hB hm _)

end Average

open Average

theorem avg_meas (hA : Profile A) (hB : Profile B) (hm : Profile m) (hr : 0 < r) :
    Measurable (avg A B m r) := by
  let g := fun z : ℝ × ℝ =>
    ∫ w in square, kernel A B m (z + shift r w) ∂volume.prod volume
  have hg : Measurable g := ((translate_meas hA hB hm r).stronglyMeasurable.integral_prod_right'
    (ν := (volume.prod volume).restrict square)).measurable
  have hs : MeasurableSet {z : ℝ × ℝ | r ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2+r/2 ≤ 1} :=
    (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_fst measurable_snd).inter
        (measurableSet_le (measurable_snd.add measurable_const) measurable_const))
  have he : avg A B m r = fun z => if r ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2+r/2 ≤ 1
      then g z else 0 := by
    funext z
    unfold avg
    split
    · exact translate_eq hA hB hm hr (by assumption)
    · rfl
  rw [he]
  exact Measurable.ite hs hg measurable_const

theorem avg_le (hA : Profile A) (hB : Profile B) (hm : Profile m) (hr : 0 < r) :
    (∫⁻ z in tri, ENNReal.ofReal (avg A B m r z) ∂volume.prod volume) ≤
      ENNReal.ofReal (losses A B m) := by
  let f := fun z w : ℝ × ℝ => ENNReal.ofReal (kernel A B m (z + shift r w))
  have hf : Measurable (Function.uncurry f) := (translate_meas hA hB hm r).ennreal_ofReal
  calc
    _ ≤ ∫⁻ z, ∫⁻ w in square, f z w ∂volume.prod volume ∂volume.prod volume := by
      apply lintegral_mono' Measure.restrict_le_self
      intro z
      change ENNReal.ofReal (avg A B m r z) ≤ ∫⁻ w in square, f z w ∂volume.prod volume
      unfold avg
      split
      · rename_i hz
        rw [translate_eq hA hB hm hr hz, ofReal_integral_eq_lintegral_ofReal
          (translate_int hA hB hm r z) (ae_of_all _ fun _ => kernel_nn hA hB hm _)]
      · rw [ENNReal.ofReal_zero]
        exact bot_le
    _ = ∫⁻ w in square, ∫⁻ z, f z w ∂volume.prod volume ∂volume.prod volume :=
      lintegral_lintegral_swap hf.aemeasurable
    _ = ∫⁻ _w in square, ENNReal.ofReal (losses A B m) ∂volume.prod volume := by
      apply lintegral_congr
      intro w
      rw [← kernel_integral hA hB hm, ofReal_integral_eq_lintegral_ofReal
        (kernel_int hA hB hm) (ae_of_all _ (kernel_nn hA hB hm))]
      exact lintegral_add_right_eq_self
        (fun z => ENNReal.ofReal (kernel A B m z)) (shift r w)
    _ = _ := by rw [setLIntegral_const, square_mass, mul_one]

end LocalPollard
