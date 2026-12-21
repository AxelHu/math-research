import ExposureLength.LimitProjection

/-! Instability forces two independent directions modulo the
forms bounded by the reference function. This applies to any
nonnegative reference function on an arbitrary set. -/

noncomputable section
namespace TangentChains.LimitRank

open Reduction Deletion Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {R : E → ℝ} {g h f : E →ₗ[ℝ] ℝ}
    {D : Submodule ℝ (E →ₗ[ℝ] ℝ)} {x : E}

variable [FiniteDimensional ℝ E]

theorem SmallLift.stable (hl : SmallLift K R) (hr : ∀ x ∈ K, 0 ≤ R x) :
    Stable K R := by
  obtain ⟨C,hC,hrep⟩ := hl
  refine ⟨1/C,one_div_pos.mpr hC,?_⟩
  intro f hf hn ha x hx
  constructor
  · intro he
    by_contra hne
    have hp := (hr _ hx).lt_of_ne (Ne.symm hne)
    obtain ⟨y,hy,hb⟩ := hrep _ hx
    let A := LinearMap.toContinuousLinearMap f
    have hh : -f y ≤ ‖A‖ * ‖y‖ := by
      refine (neg_le_abs _).trans ?_
      rw [← Real.norm_eq_abs]
      exact A.le_opNorm y
    have hh' := hh.trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
    rw [← mul_assoc] at hh'
    have hl' : ‖A‖ * C < 1 := (lt_div_iff₀ hC).mp hn
    have ht := hh'.trans_lt (mul_lt_mul_of_pos_right hl' hp)
    linarith only [he,ht,hb _ hf ha]
  intro hz
  rw [face_span_zero hf hx hz,hz,add_zero]

theorem normal_outside (hr : ∀ x ∈ K, 0 ≤ R x) (hs : ¬Stable K R) :
    ∃ h ∈ DualFace K R, h ∉ bounded K R := by
  by_contra! hn
  exact hs ((smallLift_of_bounded hr (Submodule.span_le.mpr fun _ hf => hn _ hf)).stable hr)

theorem second_normal (hr : ∀ x ∈ K, 0 ≤ R x) (hs : ¬Stable K R)
    (hh : h ∈ DualFace K R) (hu : h ∉ bounded K R) :
    ∃ g ∈ DualFace K R, g ∉ bounded K R ⊔ Submodule.span ℝ ({h} : Set (E →ₗ[ℝ] ℝ)) := by
  by_contra! hn
  exact hs ((smallLift_of_axis hr hh hu (Submodule.span_le.mpr fun _ hf => hn _ hf)).stable hr)

theorem codimension_two (hr : ∀ x ∈ K, 0 ≤ R x) (hs : ¬Stable K R)
    (hd : Submodule.span ℝ (DualFace K R) ≤ D) :
    finrank ℝ (D ⊓ bounded K R : Submodule ℝ (E →ₗ[ℝ] ℝ)) + 2 ≤ finrank ℝ D := by
  obtain ⟨h,hh,hu⟩ := normal_outside hr hs
  obtain ⟨g,hg,hg'⟩ := second_normal hr hs hh hu
  let A := D ⊓ bounded K R
  let B := A ⊔ Submodule.span ℝ ({h} : Set (E →ₗ[ℝ] ℝ))
  have hh' : h ∈ B := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  have hab : A < B := lt_of_le_not_ge le_sup_left fun e => hu (e hh').2
  have hle : B ≤ D := sup_le inf_le_left (Submodule.span_le.mpr (by
    rintro _ rfl
    exact hd (Submodule.subset_span hh)))
  have hsub : B ≤ bounded K R ⊔ Submodule.span ℝ ({h} : Set (E →ₗ[ℝ] ℝ)) :=
    sup_le_sup_right (show A ≤ bounded K R from inf_le_right) _
  have hbd : B < D := lt_of_le_not_ge hle fun e =>
    hg' (hsub (e (hd (Submodule.subset_span hg))))
  exact Nat.succ_le_of_lt (lt_of_le_of_lt (Submodule.finrank_lt_finrank_of_lt hab)
    (Submodule.finrank_lt_finrank_of_lt hbd))

end TangentChains.LimitRank
