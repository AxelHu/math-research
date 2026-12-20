import TangentChains.Inward

/-! The D test of Section 7. Both the ordinary stability conclusion
and a uniform relative perturbation estimate follow from it. -/

noncomputable section
namespace TangentChains

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    {F : ι → E →ₗ[ℝ] ℝ} {h : E →ₗ[ℝ] ℝ} {R : E → ℝ}

def DominationFor (K : Set E) (ι : Type*) : Prop :=
  ∀ (F : ι → E →ₗ[ℝ] ℝ) (R : E → ℝ), MaximumOn K F R → (∀ p ∈ K, 0 ≤ R p) →
    ∀ h ∈ DualFace K R, ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, h p ≤ C * R p

theorem MaximumOn.cover (hm : MaximumOn K F R) (hr : ∀ p ∈ K, 0 ≤ R p)
    (hh : h ∈ DualFace K R) : PositiveCover K F h := by
  intro p hp hv
  obtain ⟨i,hi⟩ := (hm _ hp).2
  exact ⟨i,hi.symm ▸ lt_of_le_of_ne (hr _ hp) fun he => hv.ne' ((hh _ hp).2 he.symm)⟩

theorem Margin.dominates (hu : Margin K F h) (hm : MaximumOn K F R)
    (hr : ∀ p ∈ K, 0 ≤ R p) : ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, h p ≤ C * R p := by
  obtain ⟨C,hC,hb⟩ := hu
  refine ⟨C,hC.le,?_⟩
  intro p hp
  rcases le_or_gt (h p) 0 with he|he
  · exact he.trans (mul_nonneg hC.le (hr p hp))
  obtain ⟨i,hi⟩ := hb p hp he
  exact hi.trans (mul_le_mul_of_nonneg_left ((hm p hp).1 i) hC.le)

variable [FiniteDimensional ℝ E]

theorem ConeHyp.domination_regular [Finite ι] (hc : ConeHyp K)
    (hs : ∀ p ∈ K, p ≠ 0 → SmoothAt K p) : DominationFor K ι := by
  intro F R hm hr h hh
  exact (hc.margin_regular hs (fun p hp => (hh p hp).1)
    (hm.cover hr hh)).dominates hm hr

theorem DominationFor.relative (hd : DominationFor K ι) (hm : MaximumOn K F R)
    (hr : ∀ p ∈ K, 0 ≤ R p) :
    ∃ C : ℝ, 0 < C ∧ ∀ f ∈ Submodule.span ℝ (DualFace K R), ∀ p ∈ K,
      |f p| ≤ ‖LinearMap.toContinuousLinearMap f‖ * C * R p := by
  obtain ⟨h,hh,hu⟩ := face_gauge K R
  obtain ⟨C,hC,hb⟩ := hd _ _ hm hr _ hh
  refine ⟨C+1,by linarith,?_⟩
  intro f hf p hp
  rw [mul_assoc]
  exact (hu f hf p hp).trans (mul_le_mul_of_nonneg_left ((hb p hp).trans
    (mul_le_mul_of_nonneg_right (lt_add_one C).le (hr p hp))) (norm_nonneg _))

theorem DominationFor.stable (hd : DominationFor K ι) : StableFor K ι := by
  intro F R hm hr
  obtain ⟨C,hC,hb⟩ := hd.relative hm hr
  refine ⟨1/C,div_pos one_pos hC,?_⟩
  intro f hf hn _ p hp
  constructor
  · intro he
    rcases (hr _ hp).eq_or_lt with h0|hv
    · exact h0.symm
    have hh := hb f hf p hp
    have hl := mul_lt_mul_of_pos_right ((lt_div_iff₀ hC).mp hn) hv
    linarith only [he,hh,hl,neg_le_abs (f p)]
  intro hz
  rw [face_span_zero hf hp hz,hz,add_zero]

end TangentChains
