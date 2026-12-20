import ExposureLength.TangentDual

/-! One extra inequality suffices when the final face contains
real radial points outside the linear part. -/

noncomputable section
namespace TangentChains.Length

open Reduction
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K B : Set E} {p : E} {n : ℕ} {h : E →ₗ[ℝ] ℝ}

theorem mixed_point (hg : Region B) {q : E →ₗ[ℝ] ℝ}
    (hh : h ∈ DualPos B) (hv : ∃ y ∈ B, 0 < h y) (hn : ∃ z ∈ B, q z < 0) :
    ∃ x ∈ B, 0 < h x ∧ q x < 0 := by
  obtain ⟨y,hy,hy'⟩ := hv
  obtain ⟨z,hz,hz'⟩ := hn
  let t := (|q y|+1) / (-q z)
  have ht : 0 < t := div_pos (add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos)
    (neg_pos.mpr hz')
  refine ⟨y + t • z,hg.add hy (hg.scale ht.le hz),?_,?_⟩
  · rw [map_add,map_smul,smul_eq_mul]
    exact add_pos_of_pos_of_nonneg hy' (mul_nonneg ht.le (hh z hz))
  have he : t * (-q z) = |q y|+1 := div_mul_cancel₀ _ (neg_ne_zero.mpr hz'.ne)
  rw [map_add,map_smul,smul_eq_mul]
  linarith only [he,le_abs_self (q y)]

theorem residual_cut (hc : ConeHyp K) (hs : Steps (tangent K p) B n)
    (hd : ¬B ⊆ closure (radial K p ∩ B)) (hh : h ∈ DualPos (tangent K p))
    (hv : ∃ y ∈ B, 0 < h y) :
    ∃ L : E →ₗ[ℝ] ℝ, L p = 0 ∧ (∀ k ∈ K ∩ B, 0 < h k → 0 < L k) ∧
      ∃ x ∈ B, 0 < h x ∧ L x ≤ 0 := by
  obtain ⟨hg,hp⟩ := hs.inherit (tangent_region hc p) (tangent_axis hc p)
  obtain ⟨z,hz,hz'⟩ := Set.not_subset.mp hd
  have hr := (radial_region hc p).inter hg
  obtain ⟨q,hq,hq'⟩ := hr.close.separate isClosed_closure hz'
  have hq0 : q p = 0 :=
    zero_axis hq ⟨subset_closure ⟨(radial_axis hc p).1,hp.1⟩,
      subset_closure ⟨(radial_axis hc p).2,hp.2⟩⟩
  have hh' : h ∈ DualPos B := fun _ hy => hh _ (hs.subset hy)
  obtain ⟨x,hx,hpos,hneg⟩ := mixed_point hg hh' hv ⟨z,hz,hq'⟩
  let t := -(q x) / h x
  have ht : 0 < t := div_pos (neg_pos.mpr hneg) hpos
  refine ⟨q + t • h,?_,?_,x,hx,hpos,?_⟩
  · rw [LinearMap.add_apply,LinearMap.smul_apply,hq0,zero_axis hh' hp,smul_zero,add_zero]
  · intro k hk hk'
    have hk0 := hq k (subset_closure ⟨into_radial p hk.1,hk.2⟩)
    exact add_pos_of_nonneg_of_pos hk0 (mul_pos ht hk')
  change q x + (-(q x) / h x) * h x ≤ 0
  rw [div_mul_cancel₀ _ hpos.ne',add_neg_cancel]

end TangentChains.Length
