import TwoLines.RadiusInterpolation

/-!
# Exact dimensionality of the self-conformal law

The value is the entropy per letter divided by the Lyapunov exponent.
Measurable full sets of addresses are transported by injective Borel
coding, so the assertion concerns the actual pushforward probability.
-/

namespace TwoLines

noncomputable section

open Set MeasureTheory Filter Topology

theorem good_addresses {P : ℝ → Prop} (h : ∀ᵐ x ∂lengthLaw, P x) :
    ∃ S : Set ℝ, S ⊆ Ico (0:ℝ) 1 ∧ MeasurableSet S ∧ lengthLaw S = 1 ∧
      ∀ x ∈ S, P x := by
  obtain ⟨B, hb, hm, hz⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have he : ∀ᵐ x ∂lengthLaw, x ∉ B := by simpa only [ae_iff, not_not, setOf_mem_eq] using hz
  refine ⟨Ico (0:ℝ) 1 \ B, diff_subset, measurableSet_Ico.diff hm, ?_,
    fun x hx => by_contra fun hn => hx.2 (hb hn)⟩
  rw [← mem_ae_iff_prob_eq_one (measurableSet_Ico.diff hm)]
  exact (lengthLaw_ae_interior.and he).mono fun _ hx =>
    ⟨Ioo_subset_Ico_self hx.1, hx.2⟩

variable (N : ℕ) [NeZero N]

theorem code_image_borel {S : Set ℝ} (hs : S ⊆ Ico (0:ℝ) 1) (hm : MeasurableSet S) :
    MeasurableSet (code N '' S) :=
  hm.image_of_measurable_injOn (code_measurable N) ((code_injOn N).mono hs)

theorem code_image_full {S : Set ℝ} (hs : S ⊆ Ico (0:ℝ) 1) (hm : MeasurableSet S)
    (hf : lengthLaw S = 1) : law N (code N '' S) = 1 := by
  apply one_le_prob_iff.mp
  rw [law, Measure.map_apply (code_measurable N) (code_image_borel N hs hm), ← hf]
  exact measure_mono (subset_preimage_image _ _)

theorem law_ae_code {P : ℂ → Prop} (h : ∀ᵐ x ∂lengthLaw, P (code N x)) :
    ∀ᵐ z ∂law N, P z := by
  obtain ⟨S, hs, hm, hf, hp⟩ := good_addresses h
  have hall := (mem_ae_iff_prob_eq_one (code_image_borel N hs hm)).mpr
    (code_image_full N hs hm hf)
  filter_upwards [hall] with z hz
  obtain ⟨x, hx, rfl⟩ := hz
  exact hp x hx

theorem localRatio_code_limit {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1)
    (h : Tendsto (fun n : ℕ => costSum N n x / n) atTop (𝓝 (lyapunov N))) :
    Tendsto (localRatio (law N) (code N x)) (𝓝[>] 0) (𝓝 (dimensionRate N)) := by
  obtain ⟨k, hk⟩ := cell_sandwich N
  exact pointwise_of_sampled_mass (one_lt_radix N) (lyapunov_pos N)
    (fun n => innerRadius_pos N n x) (fun n => innerRadius_lt_one N n x)
    (innerRadius_tendsto N x) (innerRadius_log_limit N h) (hk x hx)

theorem law_exact : ExactDimensional (law N) (dimensionRate N) := by
  apply law_ae_code
  filter_upwards [lengthLaw_ae_interior, ae_cost_average N] with x hx h
  exact localRatio_code_limit N (Ioo_subset_Ico_self hx) h

end
end TwoLines
