import ChainOptima.Direction

/-! Full optimizer classification on the closed interval. At its
outer endpoint an extra optimizer must expend the entire primary gap
and minimize the secondary cost among all finite chains. -/

noncomputable section
namespace ChainOptima

open SharpChain MeasureTheory
open scoped NNReal

variable {α : Type*} [MeasurableSpace α] [PartialOrder α] {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {T : Finset α} {e : ℝ} {a b : ℝ≥0}

theorem DistanceGap.threshold (h : DistanceGap μ e)
    (ha : 0 < (a:ℝ)) (hb : 0 < (b:ℝ))
    (hs : (b:ℝ) * (slope μ ν - chainDistance ν) ≤ (a:ℝ) * e) :
    BestChain (a • μ + b • ν) T ↔ LexChain μ ν T ∨
      ((b:ℝ) * (slope μ ν - chainDistance ν) = (a:ℝ) * e ∧
        μ.real (T : Set α)ᶜ = chainDistance μ + e ∧ BestChain ν T) := by
  have hv := h.affine_exact hs
  constructor
  · intro ht
    have he := ht.2.trans hv
    rw [pair_real] at he
    rcases lt_or_ge (μ.real (T : Set α)ᶜ) (chainDistance μ + e) with hx|hx
    · have hm := h.gap T ht.1 hx
      rw [hm.2] at he
      have hn := mul_left_cancel₀ hb.ne' (add_left_cancel he)
      exact Or.inl ⟨hm,fun _ hu => hn.trans_le (slope_le ν hu)⟩
    have hy := distance_le ν T ht.1
    have hx' := mul_le_mul_of_nonneg_left hx ha.le
    have hy' := mul_le_mul_of_nonneg_left hy hb.le
    refine Or.inr ⟨le_antisymm hs ?_,le_antisymm ?_ hx,ht.1,le_antisymm ?_ hy⟩
    · linarith only [hx',hy',he]
    · apply le_of_mul_le_mul_left _ ha
      linarith only [hs,hy',he]
    apply le_of_mul_le_mul_left _ hb
    linarith only [hs,hx',he]
  rintro (ht|⟨hs',hm,hn⟩)
  · exact ⟨ht.1.1,by rw [hv,pair_real,ht.1.2,ht.slope_eq]⟩
  refine ⟨hn.1,?_⟩
  rw [hv,pair_real,hm,hn.2]
  linarith only [hs']

theorem DistanceGap.strict_threshold (h : DistanceGap μ e) (hb : 0 < (b:ℝ))
    (hs : (b:ℝ) * (slope μ ν - chainDistance ν) < (a:ℝ) * e) :
    BestChain (a • μ + b • ν) T ↔ LexChain μ ν T := by
  have hp := (mul_nonneg hb.le (sub_nonneg.mpr (h.lower_slope ν))).trans_lt hs
  have ha : 0 < (a:ℝ) := pos_of_mul_pos_left hp h.pos.le
  rw [h.threshold ha hb hs.le]
  simp only [hs.ne,false_and,or_false]

end ChainOptima
