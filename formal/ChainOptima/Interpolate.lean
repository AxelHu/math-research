import ChainOptima.Mixing
import ChainOptima.Margin
import ChainOptima.Threshold

/-! Interpolate the margin along each segment on which the optimum
cost is affine. The segment length is uniform over bounded directions. -/

noncomputable section
namespace ChainOptima

open SharpChain MeasureTheory Set
open scoped Classical

theorem admissible_length {e M : ℝ} (he : 0 < e) (hm : 0 ≤ M) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ * M ≤ (1-δ) * e := by
  have hp := add_pos_of_nonneg_of_pos hm he
  refine ⟨e/(M+e),div_pos he hp,(div_le_one hp).mpr (le_add_of_nonneg_left hm),?_⟩
  linarith only [div_mul_cancel₀ e hp.ne']

variable {α : Type*} [MeasurableSpace α] [PartialOrder α] {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {e M δ t L : ℝ} {F : Finset α}

theorem DistanceGap.blend_affine (h : DistanceGap μ e) (ht : t ∈ Icc (0:ℝ) 1)
    (hs : t * ν.real univ ≤ (1-t) * e) :
    chainDistance (blend μ ν t) = (1-t) * chainDistance μ + t * slope μ ν := by
  have hh : (t.toNNReal:ℝ) * (slope μ ν - chainDistance ν) ≤ ((1-t).toNNReal:ℝ) * e := by
    rw [Real.coe_toNNReal _ ht.1,Real.coe_toNNReal _ (sub_nonneg.mpr ht.2)]
    exact (mul_le_mul_of_nonneg_left
      ((sub_le_self _ (distance_nonneg ν)).trans (h.slope_le_total ν)) ht.1).trans hs
  simpa only [blend,Real.coe_toNNReal _ ht.1,Real.coe_toNNReal _ (sub_nonneg.mpr ht.2)]
    using h.affine_exact hh

theorem Margin.interpolate (h : DistanceGap μ e) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hs : δ * ν.real univ ≤ (1-δ) * e) (h0 : Margin F L μ)
    (h1 : Margin F L (blend μ ν δ)) (ht : t ∈ Icc 0 δ) : Margin F L (blend μ ν t) := by
  have hs' : t * ν.real univ ≤ (1-t) * e := by
    refine (mul_le_mul_of_nonneg_right ht.2 measureReal_nonneg).trans (hs.trans ?_)
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left ht.2 _) h.pos.le
  have hd' : δ ∈ Icc (0:ℝ) 1 := ⟨hδ.le,hd⟩
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1,ht.2.trans hd⟩
  intro T hT
  have hh := h1 T hT
  rw [h.blend_affine hd' hs,blend_real _ _ hd',blend_real _ _ hd'] at hh
  rw [h.blend_affine ht' hs',blend_real _ _ ht',blend_real _ _ ht']
  apply le_of_mul_le_mul_left _ hδ
  have ha := mul_le_mul_of_nonneg_left (h0 T hT) (sub_nonneg.mpr ht.2)
  have hb := mul_le_mul_of_nonneg_left hh ht.1
  linarith only [ha,hb]

end ChainOptima
