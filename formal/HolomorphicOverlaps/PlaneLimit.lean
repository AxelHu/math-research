import HolomorphicOverlaps.PlaneSpan

/-!
# Complex dilation and extraction of a homogeneous term
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Filter Topology

variable {ι : Type*} {Ω : Set ℂ} {φ : ι → ℂ → ℂ} {f : List ι} {μ : ℂ}
  {G : Space} {F H : ℂ → ℂ} {n : ℕ}

lemma Carries.limit {a : ℕ → ℂ → ℂ} (ha : ∀ j, Carries φ G (a j))
    (hG : CompactClosed Ω G) (hr : ∀ i, Regular Ω (φ i))
    (h : LocalLimit Ω a F) : Carries φ G F := by
  intro w c
  refine hG _ _ (fun j => ha j w c) ?_
  intro K hc hk
  have hw := Regular.words hr w
  have him := hc.image_of_continuousOn (hw.analytic.continuousOn.mono hk)
  have hh := h _ him (image_subset_iff.mpr fun _ hz => hw.maps (hk hz))
  have hd : ContinuousOn (fun z => c * inverseDerivative (word φ w) z) K :=
    continuousOn_const.mul (hw.reciprocal.continuousOn.mono hk)
  obtain ⟨B, hb⟩ := hc.exists_bound_of_continuousOn hd
  rw [Metric.tendstoUniformlyOn_iff] at hh ⊢
  intro ε he
  have hp : 0 < max B 1 := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [hh (ε / max B 1) (div_pos he hp)] with j hj z hz
  have h₁ := hj _ (mem_image_of_mem (word φ w) hz)
  have h₂ : ‖c * inverseDerivative (word φ w) z‖ ≤ max B 1 := (hb z hz).trans (le_max_left _ _)
  rw [dist_eq_norm, ← sub_mul, ← mul_sub, mul_comm c, mul_assoc, norm_mul, ← dist_eq_norm]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h₂ dist_nonneg) ((lt_div_iff₀ hp).mp h₁)

lemma Chart.dilate (h : Chart Ω φ f μ) (hG : CompactClosed Ω G)
    (hf : Carries φ G F) : Carries φ G (fun z => F (μ*z)) := by
  refine ((hf.by_word hG h.letters f).scale μ).congr hG h.letters ?_
  intro z hz
  change μ * pullback (word φ f) F z = F (μ*z)
  rw [pullback, h.linear z hz, h.linear_deriv hz]
  field_simp [h.nonzero]

def normalized (μ : ℂ) (n : ℕ) (F : ℂ → ℂ) (j : ℕ) (z : ℂ) :=
  ((μ^j)^n)⁻¹ * F (μ^j * z)

lemma Chart.normalized (h : Chart Ω φ f μ) (hG : CompactClosed Ω G)
    (hf : Carries φ G F) (n j : ℕ) : Carries φ G (HolomorphicOverlaps.normalized μ n F j) := by
  have hh : Carries φ G (fun z => F (μ^j * z)) := by
    induction j with
    | zero => simpa using hf
    | succ j ih => simpa only [pow_succ, mul_assoc] using h.dilate hG ih
  exact hh.scale _

lemma normalized_limit (h : Chart Ω φ f μ)
    (hH : ContinuousAt H 0) (he : ∀ᶠ z in 𝓝 (0:ℂ), F z = z^n * H z) :
    LocalLimit Ω (normalized μ n F) (fun z => z^n * H 0) := by
  apply localLimit_of_joint h.domain ((analyticOnNhd_id.pow n).mul analyticOnNhd_const)
  intro x _
  have hx : Tendsto (fun p : ℕ × ℂ => p.2) (moving x) (𝓝 x) := tendsto_snd
  have hv : Tendsto (fun p : ℕ × ℂ => μ^p.1 * p.2) (moving x) (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one h.shrink).comp
      (show Tendsto Prod.fst (moving x) atTop from tendsto_fst)).mul hx
  refine ((hx.pow n).mul (hH.tendsto.comp hv)).congr' ?_
  filter_upwards [hv.eventually he] with p hp
  simp only [Function.comp_apply, normalized, hp, mul_pow, mul_assoc,
    inv_mul_cancel_left₀ (pow_ne_zero n (pow_ne_zero p.1 h.nonzero))]

lemma Chart.extract (h : Chart Ω φ f μ) (hG : CompactClosed Ω G) (hf : Carries φ G F)
    (ha : AnalyticAt ℂ H 0) (he : ∀ᶠ z in 𝓝 (0:ℂ), F z = z^n * H z) (hn : H 0 ≠ 0) :
    Carries φ G (fun z => z^n) := by
  have hh := Carries.limit (h.normalized hG hf n) hG h.letters
    (normalized_limit h ha.continuousAt he)
  convert hh.scale ((H 0)⁻¹) using 1
  funext z
  field_simp

end HolomorphicOverlaps
