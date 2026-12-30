module

public import PriceLine.Density

/-!
# Total variation of small-scale changes

The chart includes the separation d and all k+1 remaining variables.
The measure used here is the product of Lebesgue measure on (0,1]
and Lebesgue measure on the remaining coordinates. No integrability
of an untruncated density is assumed.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Line

open MeasureTheory

def chartVolume (k : ℕ) : Measure (ℝ × Chart k) :=
  (volume.restrict (Set.Ioc (0 : ℝ) 1)).prod volume

variable {k : ℕ} {C K R : ℝ} {G H : ℝ × Chart k → ℝ}

theorem Cubic.joint (h : Cubic C K R G) : Integrable G (chartVolume k) := by
  unfold chartVolume
  apply (integrable_prod_iff h.measurable.aestronglyMeasurable).mpr
  refine ⟨(ae_restrict_mem measurableSet_Ioc).mono fun _ hd => h.slice_integrable hd,?_⟩
  let B := (2*K)^(k+1)*C*R
  have hb : 0 ≤ B :=
    mul_nonneg (mul_nonneg (pow_nonneg (mul_nonneg (by norm_num) h.factor) _) h.constant) h.radius
  have hm : StronglyMeasurable (fun d => ∫ z, ‖G (d,z)‖) :=
    h.measurable.stronglyMeasurable.norm.integral_prod_right'
  refine IntegrableOn.of_bound measure_Ioc_lt_top hm.aestronglyMeasurable B
    ((ae_restrict_mem measurableSet_Ioc).mono fun d hd => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp only [Real.norm_eq_abs]
  exact (h.marginal hd).trans (mul_le_of_le_one_right hb hd.2)

/-- Changing the density only for d ≤ t costs O(t²) in total variation.
Use t = 2ε for a cutoff at scale ε. -/
theorem Cubic.variation (h : Cubic C K R G) (h' : Cubic C K R H)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (he : ∀ d ∈ Set.Ioc t 1, ∀ z, G (d,z) = H (d,z)) :
    ∫ p, |G p - H p| ∂chartVolume k ≤ 2 * (2*K)^(k+1)*C*R*t^2 := by
  let B := (2*K)^(k+1)*C*R
  have hb : 0 ≤ B :=
    mul_nonneg (mul_nonneg (pow_nonneg (mul_nonneg (by norm_num) h.factor) _) h.constant) h.radius
  have hi : Integrable (fun p => |G p - H p|) (chartVolume k) := (h.joint.sub h'.joint).abs
  unfold chartVolume at hi ⊢
  rw [integral_prod _ hi]
  have hsub : Set.Ioc (0 : ℝ) t ⊆ Set.Ioc 0 1 := Set.Ioc_subset_Ioc le_rfl ht.2
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc hsub]
  · have hslice : IntegrableOn (fun d => ∫ z, |G (d,z) - H (d,z)|) (Set.Ioc 0 1) :=
      hi.integral_prod_left
    have hbound (d : ℝ) (hd : d ∈ Set.Ioc 0 t) :
        ∫ z, |G (d,z) - H (d,z)| ≤ 2*B*t := by
      have hg := h.slice_integrable (hsub hd)
      have hs := h'.slice_integrable (hsub hd)
      refine (integral_mono (hg.sub hs).abs (hg.abs.add hs.abs)
        (fun z => abs_sub (G (d,z)) (H (d,z)))).trans ?_
      simp only [Pi.add_apply]
      rw [integral_add hg.abs hs.abs]
      have h₁ := (h.marginal (hsub hd)).trans (mul_le_mul_of_nonneg_left hd.2 hb)
      have h₂ := (h'.marginal (hsub hd)).trans (mul_le_mul_of_nonneg_left hd.2 hb)
      linarith only [h₁,h₂]
    refine (setIntegral_mono_on (hslice.mono_set hsub)
      (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc hbound).trans ?_
    rw [setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left ht.1,smul_eq_mul]
    exact le_of_eq (by unfold B; ring)
  intro d hd
  have ho : d ∈ Set.Ioc t 1 := ⟨lt_of_not_ge (fun hn => hd.2 ⟨hd.1.1,hn⟩),hd.1.2⟩
  simp only [he d ho,sub_self,abs_zero,integral_zero]

/-- The same error estimate holds simultaneously on every event. -/
theorem Cubic.event (h : Cubic C K R G) (h' : Cubic C K R H)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (he : ∀ d ∈ Set.Ioc t 1, ∀ z, G (d,z) = H (d,z)) (S : Set (ℝ × Chart k)) :
    |(∫ p in S, G p ∂chartVolume k) - ∫ p in S, H p ∂chartVolume k| ≤
      2 * (2*K)^(k+1)*C*R*t^2 := by
  rw [← integral_sub h.joint.integrableOn h'.joint.integrableOn,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [Real.norm_eq_abs]
  have hi : Integrable (fun p => |G p - H p|) (chartVolume k) := (h.joint.sub h'.joint).abs
  exact (setIntegral_le_integral hi (Filter.Eventually.of_forall fun _ => abs_nonneg _)).trans
    (h.variation h' ht he)

open Filter Topology

/-- Remove the cutoff after calculating integrals, without taking any
limit of prices. The event does not need a regular boundary. -/
theorem Cubic.event_limit (h : Cubic C K R G) (F : ℝ → ℝ × Chart k → ℝ)
    (hf : ∀ t ∈ Set.Ioc (0 : ℝ) 1, Cubic C K R (F t))
    (he : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ d ∈ Set.Ioc t 1, ∀ z, G (d,z) = F t (d,z))
    (S : Set (ℝ × Chart k)) :
    Tendsto (fun t => ∫ p in S, F t p ∂chartVolume k) (𝓝[>] 0)
      (𝓝 (∫ p in S, G p ∂chartVolume k)) := by
  let B := 2 * (2*K)^(k+1)*C*R
  have ht : Tendsto (fun t : ℝ => B*t^2) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => B*t^2) := continuous_const.mul (continuous_id.pow 2)
    simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero] using
      (hc.continuousAt (x := 0)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t hmem
  rw [dist_comm,Real.dist_eq]
  exact h.event (hf t hmem) ⟨hmem.1.le,hmem.2⟩ (he t hmem) S

end PhasePrices.Line
