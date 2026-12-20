import TangentChains.CompactCover

/-! Strict positivity against every nonzero support makes a direction
attainable after addition of a positive multiple of the base point. -/

noncomputable section
namespace TangentChains

open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} {p z : E} {F : ι → E →ₗ[ℝ] ℝ} {h : E →ₗ[ℝ] ℝ}

def SmoothAt (K : Set E) (p : E) : Prop :=
  ∀ f ∈ DualPos K, ∀ g ∈ DualPos K, f p = 0 → g p = 0 → f ≠ 0 → g ≠ 0 →
    ∃ c : ℝ, 0 < c ∧ f = c • g

theorem ConeHyp.inward (hc : ConeHyp K) (hp : p ∈ K)
    (hz : ∀ f ∈ DualPos K, f p = 0 → f ≠ 0 → 0 < f z) :
    ∃ r : ℝ, 0 < r ∧ z + r • p ∈ K := by
  let D := {f : E →L[ℝ] ℝ | ∀ q ∈ K, 0 ≤ f q}
  have he (q : E) : Continuous (fun f : E →L[ℝ] ℝ => f q) :=
    (ContinuousLinearMap.apply ℝ ℝ q).continuous
  have hd : IsClosed D := by
    simp only [D,Set.setOf_forall]
    exact isClosed_iInter fun q => isClosed_iInter fun _ =>
      isClosed_le continuous_const (he q)
  let W := (Metric.sphere (0 : E →L[ℝ] ℝ) 1 ∩ D) ∩ {f | f z ≤ 0}
  have hw : IsCompact W :=
    ((isCompact_sphere _ _).inter_right hd).inter_right (isClosed_le (he z) continuous_const)
  have hp' : ∀ f ∈ W, ∃ _ : Unit, 0 < f p := by
    rintro f ⟨⟨hf,hg⟩,hu⟩
    refine ⟨(),lt_of_le_of_ne (hg _ hp) fun heq => ?_⟩
    apply (hz f.toLinearMap hg heq.symm _).not_ge hu
    intro he'
    have hf0 : f = 0 := ContinuousLinearMap.ext fun x => DFunLike.congr_fun he' x
    simp [hf0] at hf
  obtain ⟨r,hr,hr'⟩ := compact_cover hw (fun f => - f z) (he z).neg
    (fun _ : Unit => fun f => f p) (fun _ => he p) hp'
  refine ⟨r,hr,?_⟩
  by_contra h
  obtain ⟨f,hf,hn⟩ := hc.separate h
  rw [map_add,map_smul,smul_eq_mul] at hn
  have hneg : f z < 0 := by linarith only [hn,mul_nonneg hr.le (hf _ hp)]
  let g := LinearMap.toContinuousLinearMap f
  have hg : g ≠ 0 := fun hg0 => by
    have hv : g z = 0 := DFunLike.congr_fun hg0 z
    exact hneg.ne hv
  have hu := inv_pos.mpr (norm_pos_iff.mpr hg)
  have hh : ‖g‖⁻¹ • g ∈ W := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hu,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)]
    · exact fun q hq => mul_nonneg hu.le (hf q hq)
    exact mul_nonpos_of_nonneg_of_nonpos hu.le hneg.le
  obtain ⟨_,hx⟩ := hr' _ hh
  change -(‖g‖⁻¹ * f z) < r * (‖g‖⁻¹ * f p) at hx
  linarith only [hx,mul_neg_of_pos_of_neg hu hn]

theorem ConeHyp.margin_of_contact [Finite ι] (hc : ConeHyp K) (hp : p ∈ K)
    (hs : SmoothAt K p) (hh : h ∈ DualPos K) (hz : h p = 0)
    (hf : ∀ i, F i p ≤ 0) (hy : PositiveCover K F h) : Margin K F h := by
  refine margin_of_halfspace ?_ _
  intro z hz'
  have hn : h ≠ 0 := by
    rintro rfl
    exact hz'.false
  have hi : ∀ f ∈ DualPos K, f p = 0 → f ≠ 0 → 0 < f z := by
    intro f hf' he hne
    obtain ⟨c,hc',rfl⟩ := hs f hf' h hh he hz hne hn
    exact mul_pos hc' hz'
  obtain ⟨r,hr,hp'⟩ := hc.inward hp hi
  obtain ⟨i,hg⟩ := hy _ hp' (by simpa [hz] using hz')
  rw [map_add,map_smul,smul_eq_mul] at hg
  exact ⟨i,hg.trans_le (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hr.le (hf i)))⟩

theorem ConeHyp.margin_regular [Finite ι] (hc : ConeHyp K)
    (hs : ∀ p ∈ K, p ≠ 0 → SmoothAt K p) (hh : h ∈ DualPos K)
    (hy : PositiveCover K F h) : Margin K F h := by
  by_cases he : ∃ p ∈ K, p ≠ 0 ∧ ∀ i, F i p ≤ 0
  · obtain ⟨p,hp,hne,hf⟩ := he
    have hz : h p = 0 := by
      rcases (hh p hp).eq_or_lt with h0|h0
      · exact h0.symm
      obtain ⟨i,hi⟩ := hy _ hp h0
      exact (hi.not_ge (hf i)).elim
    exact hc.margin_of_contact hp (hs _ hp hne) hh hz hf hy
  push Not at he
  exact hc.margin_without_zero he h

end TangentChains
