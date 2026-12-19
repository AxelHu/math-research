import CoordinateLaws.OrderCrossings

/-! Endpoints of the interval on which one count vector stays optimal.
On the right a larger slope guarantees a finite endpoint. -/

noncomputable section

namespace CoordinateLaws.Optimal
open Finset Real Classical
variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem left_vertex {q : ℝ} (hq : 0 ≤ q) {c d : ι → ℕ} (hd : Maximizes q c d) :
    ∃ t : ℝ, t ≤ q ∧ Critical c t ∧ Maximizes t c d := by
  let S := (pool c).filter fun e => meanLog e < meanLog d
  let B := insert (0 : ℝ) (S.image fun e => crossing e d)
  have hzero : (0 : ℝ) ∈ B := mem_insert_self _ _
  obtain ⟨t, ht, hmax⟩ := B.exists_max_image id ⟨0, hzero⟩
  have ht0 : 0 ≤ t := hmax 0 hzero
  have htq : t ≤ q := by
    rcases mem_insert.mp ht with h | h
    · exact h.trans_le hq
    obtain ⟨e, he, hcross⟩ := mem_image.mp h
    obtain ⟨he', hlt⟩ := mem_filter.mp he
    exact hcross.symm.trans_le ((right_iff hlt).mp (raw_max hq hd he'))
  have htd : Maximizes t c d := by
    apply max_of_pool ht0 (mem_of_max hq hd)
    intro e he
    by_cases h : meanLog e < meanLog d
    · exact (right_iff h).mpr (hmax _ (mem_insert.mpr (Or.inr
        (mem_image.mpr ⟨e, mem_filter.mpr ⟨he, h⟩, rfl⟩))))
    have hq' := raw_max hq hd he
    rw [raw_affine, raw_affine] at hq' ⊢
    linarith only [hq', mul_nonneg (sub_nonneg.mpr htq) (sub_nonneg.mpr (not_lt.mp h))]
  refine ⟨t, htq, ⟨ht0, ?_⟩, htd⟩
  rcases mem_insert.mp ht with h | h
  · exact Or.inl h
  obtain ⟨e, he, hcross⟩ := mem_image.mp h
  obtain ⟨he', hlt⟩ := mem_filter.mp he
  have heq : logValue t d = logValue t e := by
    rw [← hcross]
    exact (meet_at hlt).symm
  exact Or.inr ⟨e, d, max_of_equal ht0 htd he' heq, htd, hlt⟩

theorem right_vertex {q : ℝ} (hq : 0 ≤ q) {c d : ι → ℕ} (hd : Maximizes q c d)
    (hs : ∃ e ∈ pool c, meanLog d < meanLog e) :
    ∃ t : ℝ, q ≤ t ∧ Critical c t ∧ Maximizes t c d := by
  let S := (pool c).filter fun e => meanLog d < meanLog e
  obtain ⟨e, he, hlt⟩ := hs
  have hS : S.Nonempty := ⟨e, mem_filter.mpr ⟨he, hlt⟩⟩
  obtain ⟨f, hf, hmin⟩ := S.exists_min_image (crossing d) hS
  obtain ⟨hf', hdf⟩ := mem_filter.mp hf
  let t := crossing d f
  have hqt : q ≤ t := (left_iff hdf).mp (raw_max hq hd hf')
  have ht0 := hq.trans hqt
  have htd : Maximizes t c d := by
    apply max_of_pool ht0 (mem_of_max hq hd)
    intro g hg
    by_cases h : meanLog d < meanLog g
    · exact (left_iff h).mpr (hmin _ (mem_filter.mpr ⟨hg, h⟩))
    have hq' := raw_max hq hd hg
    rw [raw_affine, raw_affine] at hq' ⊢
    linarith only [hq', mul_nonneg (sub_nonneg.mpr hqt) (sub_nonneg.mpr (not_lt.mp h))]
  exact ⟨t, hqt, ⟨ht0, Or.inr ⟨d, f, htd, max_of_equal ht0 htd hf' (meet_at hdf), hdf⟩⟩, htd⟩

end CoordinateLaws.Optimal
