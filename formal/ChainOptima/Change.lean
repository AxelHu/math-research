import ChainOptima.Pencil

/-! Exact first transition in a pencil of finite measures. -/

noncomputable section
namespace ChainOptima

open SharpChain MeasureTheory
open scoped Classical NNReal

variable {α : Type*} [MeasurableSpace α] [PartialOrder α] {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {t e : ℝ} {b : ℝ≥0} {T : Finset α}

theorem FirstChange.initial (h : FirstChange μ ν t) (he : DistanceGap μ e)
    (hb : (b:ℝ) ≤ t) :
    chainDistance ((1:ℝ≥0) • μ + b • ν) = chainDistance μ + b * slope μ ν := by
  have hu := he.affine_upper ν 1 b
  rw [NNReal.coe_one,one_mul] at hu
  refine le_antisymm hu (le_csInf (outside_nonempty _) ?_)
  rintro _ ⟨T,ht,rfl⟩
  rw [pair_real,NNReal.coe_one,one_mul]
  have hh : b * saving μ ν T ≤ deficit μ T := by
    rcases le_total 0 (saving μ ν T) with hp|hp
    · exact (mul_le_mul_of_nonneg_right hb hp).trans (h.bound T ht)
    exact (mul_nonpos_of_nonneg_of_nonpos b.coe_nonneg hp).trans
      (sub_nonneg.mpr (distance_le μ T ht))
  unfold saving deficit at hh
  linarith only [hh]

theorem FirstChange.before (h : FirstChange μ ν t) (he : DistanceGap μ e)
    (hp : 0 < (b:ℝ)) (hb : (b:ℝ) < t) :
    BestChain ((1:ℝ≥0) • μ + b • ν) T ↔ LexChain μ ν T := by
  have hi := h.initial he hb.le
  constructor
  · intro ht
    have hh := ht.2.trans hi
    rw [pair_real,NNReal.coe_one,one_mul] at hh
    have hn : saving μ ν T ≤ 0 := by
      by_contra! hs
      have hv := (mul_lt_mul_of_pos_right hb hs).trans_le (h.bound T ht.1)
      unfold saving deficit at hv
      linarith only [hv,hh]
    have hs := sub_nonpos.mp hn
    have hf : BestChain μ T := by
      refine ⟨ht.1,le_antisymm ?_ (distance_le μ T ht.1)⟩
      linarith only [hh,mul_le_mul_of_nonneg_left hs hp.le]
    rw [hf.2] at hh
    have heq := mul_left_cancel₀ hp.ne' (add_left_cancel hh)
    exact ⟨hf,fun _ hu => heq.trans_le (slope_le _ hu)⟩
  intro ht
  exact ⟨ht.1.1,by rw [hi,pair_real,NNReal.coe_one,one_mul,ht.1.2,ht.slope_eq]⟩

theorem FirstChange.corner (h : FirstChange μ ν t) (he : DistanceGap μ e) :
    ∃ T, BestChain ((1:ℝ≥0) • μ + t.toNNReal • ν) T ∧
      ¬BestChain μ T ∧ ν.real (T : Set α)ᶜ < slope μ ν := by
  obtain ⟨T,ht,hp,hh⟩ := h.attained
  have hx := positive_deficit ht hp
  have hr := Real.coe_toNNReal t h.pos.le
  refine ⟨T,⟨ht,?_⟩,fun hb => (sub_pos.mp hx).ne' hb.2,sub_pos.mp hp⟩
  rw [h.initial he hr.le,pair_real,NNReal.coe_one,one_mul,hr]
  unfold saving deficit at hh
  linarith only [hh]

theorem FirstChange.corner_iff (h : FirstChange μ ν t) (he : DistanceGap μ e) :
    BestChain ((1:ℝ≥0) • μ + t.toNNReal • ν) T ↔
      LexChain μ ν T ∨ (LinearSet T ∧ 0 < saving μ ν T ∧ t * saving μ ν T = deficit μ T) := by
  have hr := Real.coe_toNNReal t h.pos.le
  have hv := h.initial he hr.le
  constructor
  · intro ht
    have hh := ht.2.trans hv
    rw [pair_real,NNReal.coe_one,one_mul,hr] at hh
    rcases lt_or_ge 0 (saving μ ν T) with hp|hp
    · exact Or.inr ⟨ht.1,hp,by unfold saving deficit; linarith only [hh]⟩
    have hs := sub_nonpos.mp hp
    have hf : BestChain μ T := by
      refine ⟨ht.1,le_antisymm ?_ (distance_le μ T ht.1)⟩
      linarith only [hh,mul_le_mul_of_nonneg_left hs h.pos.le]
    rw [hf.2] at hh
    have hq := mul_left_cancel₀ h.pos.ne' (add_left_cancel hh)
    exact Or.inl ⟨hf,fun _ hu => hq.trans_le (slope_le _ hu)⟩
  rintro (ht|⟨ht,_,hh⟩)
  · exact ⟨ht.1.1,by rw [hv,pair_real,NNReal.coe_one,one_mul,ht.1.2,ht.slope_eq]⟩
  refine ⟨ht,?_⟩
  rw [hv,pair_real,NNReal.coe_one,one_mul,hr]
  unfold saving deficit at hh
  linarith only [hh]

theorem FirstChange.beyond (h : FirstChange μ ν t) (hb : t < (b:ℝ)) :
    chainDistance ((1:ℝ≥0) • μ + b • ν) < chainDistance μ + b * slope μ ν := by
  obtain ⟨T,ht,hp,hh⟩ := h.attained
  refine (distance_le _ T ht).trans_lt ?_
  rw [pair_real,NNReal.coe_one,one_mul]
  have hv := hh.symm.trans_lt (mul_lt_mul_of_pos_right hb hp)
  unfold saving deficit at hv
  linarith only [hv]

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem FirstChange.unique {u : ℝ} (h : FirstChange μ ν t) (h' : FirstChange μ ν u) : t = u := by
  obtain ⟨T,ht,hp,hh⟩ := h.attained
  obtain ⟨U,hu,hq,he⟩ := h'.attained
  exact le_antisymm (le_of_mul_le_mul_right ((h.bound U hu).trans_eq he.symm) hq)
    (le_of_mul_le_mul_right ((h'.bound T ht).trans_eq hh.symm) hp)

end ChainOptima
