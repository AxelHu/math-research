import CornerTheorem
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Every open arc, including arcs through the vertical

We allow all real angle representatives.  Where cosine is nonzero the
tangent maps neighbourhoods onto neighbourhoods.  The other chart
exchanges the two coordinates, preserving the four-corner dust.
-/
noncomputable section
namespace CornerProjection.Ratio
open Set Filter MeasureTheory MeasureTheory.Measure Topology Real
open scoped ENNReal NNReal MeasureTheory

variable (p : Ratio)

theorem local_nonvertical (hd : 1/9 < p.d) {U : Set ℝ} (hu : IsOpen U)
    {θ : ℝ} (hθ : θ ∈ U) (hc : cos θ ≠ 0) (hi : ¬ InjOn (orthogonal θ) p.dust) :
    0 < volume (U ∩ {α | p.angular α = 0}) := by
  have scale (α : ℝ) (ha : cos α ≠ 0) (z : ℝ × ℝ) :
      orthogonal α z = cos α * proj (tan α) z := by
    rw [orthogonal, proj, tan_eq_sin_div_cos]
    field_simp
  have ht : tan θ ∈ p.collisions := by
    intro hin
    apply hi
    intro x hx y hy he
    rw [scale θ hc, scale θ hc] at he
    exact hin hx hy (mul_left_cancel₀ hc he)
  let V := U ∩ {α | cos α ≠ 0}
  have hv : V ∈ 𝓝 θ :=
    inter_mem (hu.mem_nhds hθ) (continuous_cos.continuousAt.eventually_ne hc)
  have hopen : tan '' V ∈ 𝓝 (tan θ) := by
    rw [← (hasStrictDerivAt_tan hc).map_nhds_eq (by positivity)]
    exact image_mem_map hv
  obtain ⟨W, hW, hWo, hWt⟩ := mem_nhds_iff.mp hopen
  have hp := p.local_zero hd hWo ⟨tan θ, hWt, ht⟩
  by_contra! hn
  let A := V ∩ {α | p.angular α = 0}
  have hA : volume A = 0 := measure_mono_null
    (show A ⊆ U ∩ {α | p.angular α = 0} from fun _ ha => ⟨ha.1.1, ha.2⟩)
    (nonpos_iff_eq_zero.mp hn)
  have hf : DifferentiableOn ℝ tan A :=
    fun _ ha => (differentiableAt_tan.mpr ha.1.2).differentiableWithinAt
  apply hp.ne'
  refine measure_mono_null ?_
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hf hA)
  rintro t ⟨htW, ht0⟩
  obtain ⟨α, hα, rfl⟩ := hW htW
  exact ⟨α, ⟨hα, p.scale_null (cos α) (scale α hα.2) ht0⟩, rfl⟩

theorem swapped (α : ℝ) (z : ℝ × ℝ) :
    orthogonal (π / 2 - α) z.swap = orthogonal α z := by
  simp [orthogonal, sin_pi_div_two_sub, cos_pi_div_two_sub, add_comm]

theorem angular_swap (α : ℝ) : p.angular (π / 2 - α) = p.angular α := by
  have he : orthogonal (π / 2 - α) '' p.dust = orthogonal α '' p.dust := by
    ext t
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.swap, ⟨hz.2, hz.1⟩, (swapped α z.swap).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.swap, ⟨hz.2, hz.1⟩, swapped α z⟩
  rw [angular, angular, he]

/-- The local part of Theorem 1.4 for any open set of real angles,
including neighbourhoods of any representative of the vertical. -/
theorem local_angles (hd : 1/9 < p.d) {U : Set ℝ} (hu : IsOpen U)
    (hit : ∃ θ ∈ U, ¬ InjOn (orthogonal θ) p.dust) :
    0 < volume (U ∩ {α | p.angular α = 0}) := by
  obtain ⟨θ, hθ, hi⟩ := hit
  by_cases hc : cos θ ≠ 0
  · exact p.local_nonvertical hd hu hθ hc hi
  let f (α : ℝ) := π / 2 - α
  have hv : IsOpen (f ⁻¹' U) := hu.preimage (by unfold f; fun_prop)
  have hm : f θ ∈ f ⁻¹' U := by simpa [f] using hθ
  have hs : cos (f θ) ≠ 0 := by
    unfold f
    rw [cos_pi_div_two_sub]
    intro hz
    have hh := sin_sq_add_cos_sq θ
    simp [hz, not_ne_iff.mp hc] at hh
  have hn : ¬ InjOn (orthogonal (f θ)) p.dust := by
    intro hin
    apply hi
    intro x hx y hy he
    have hh := hin (show x.swap ∈ p.dust from ⟨hx.2, hx.1⟩)
      (show y.swap ∈ p.dust from ⟨hy.2, hy.1⟩)
      ((swapped θ x).trans (he.trans (swapped θ y).symm))
    exact Prod.swap_injective hh
  have hp := p.local_nonvertical hd hv hm hs hn
  by_contra! hu0
  let A := U ∩ {α | p.angular α = 0}
  have hf : DifferentiableOn ℝ f A := by unfold f; fun_prop
  apply hp.ne'
  refine measure_mono_null ?_
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hf
      (nonpos_iff_eq_zero.mp hu0))
  rintro α ⟨hα, h0⟩
  exact ⟨f α, ⟨hα, (p.angular_swap α).trans h0⟩, sub_sub_cancel _ _⟩

theorem angular_period (α : ℝ) : p.angular (α + π) = 0 ↔ p.angular α = 0 := by
  have h (z) : orthogonal (α + π) z = (-1) * orthogonal α z := by
    simp [orthogonal, sin_add_pi, cos_add_pi]
    ring
  constructor
  · exact p.scale_null (-1) (fun z => by rw [h]; ring)
  · exact p.scale_null (-1) h

/-- Mattila's original half-open interval of directions. -/
theorem sharp_pi :
    (∀ᵐ θ ∂(volume.restrict (Ico (0 : ℝ) π)), 0 < p.angular θ) ↔ p.d ≤ 1/9 := by
  have period (α : ℝ) : 0 < p.angular (α + π) ↔ 0 < p.angular α :=
    pos_iff_ne_zero.trans ((not_congr (p.angular_period α)).trans pos_iff_ne_zero.symm)
  rw [← p.sharp_angles, ae_restrict_iff' measurableSet_Ico,
    ae_restrict_iff' (show MeasurableSet angles from measurableSet_Ioo)]
  constructor
  · intro h
    have ht := (measurePreserving_add_right (volume : Measure ℝ) π).quasiMeasurePreserving.ae h
    filter_upwards [h, ht] with θ h0 h1
    rintro ⟨hl,hr⟩
    rcases lt_or_ge θ 0 with hθ|hθ
    · exact (period θ).mp (h1 ⟨by linarith [pi_pos], by linarith⟩)
    · exact h0 ⟨hθ, by linarith [pi_pos]⟩
  · intro h
    have ht := (measurePreserving_add_right (volume : Measure ℝ) (-π)).quasiMeasurePreserving.ae h
    filter_upwards [h, ht, (volume : Measure ℝ).ae_ne (π/2)] with θ h0 h1 h2
    rintro ⟨hl,hr⟩
    rcases h2.lt_or_gt with hθ|hθ
    · exact h0 ⟨by linarith [pi_pos], hθ⟩
    · have hp := (period (θ + -π)).mpr (h1 ⟨by linarith, by linarith [pi_pos]⟩)
      simpa using hp

#check local_angles
#check sharp_pi
#print axioms local_nonvertical
#print axioms swapped
#print axioms angular_swap
#print axioms local_angles
#print axioms angular_period
#print axioms sharp_pi

end CornerProjection.Ratio
