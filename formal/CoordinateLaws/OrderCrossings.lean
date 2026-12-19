import CoordinateLaws.OrderCandidates

/-! Exact intersections and a finite set of actual envelope vertices. -/

noncomputable section

namespace CoordinateLaws.Optimal
open Finset Real Classical
variable {ι : Type*} [Fintype ι]

def crossing (d e : ι → ℕ) : ℝ := (entropy d - entropy e) / (meanLog e - meanLog d)

theorem left_iff {q : ℝ} {d e : ι → ℕ} (h : meanLog d < meanLog e) :
    logValue q e ≤ logValue q d ↔ q ≤ crossing d e := by
  rw [raw_affine, raw_affine, crossing, le_div_iff₀ (sub_pos.mpr h)]
  constructor <;> intro h₀ <;> linarith only [h₀]

theorem right_iff {q : ℝ} {d e : ι → ℕ} (h : meanLog d < meanLog e) :
    logValue q d ≤ logValue q e ↔ crossing d e ≤ q := by
  rw [raw_affine, raw_affine, crossing, div_le_iff₀ (sub_pos.mpr h)]
  constructor <;> intro h₀ <;> linarith only [h₀]

theorem meet_at {d e : ι → ℕ} (h : meanLog d < meanLog e) :
    logValue (crossing d e) d = logValue (crossing d e) e :=
  le_antisymm ((right_iff h).mpr le_rfl) ((left_iff h).mpr le_rfl)

def Critical (c : ι → ℕ) (q : ℝ) : Prop :=
  0 ≤ q ∧ (q = 0 ∨ ∃ d e, Maximizes q c d ∧ Maximizes q c e ∧ meanLog d < meanLog e)

def vertices (c : ι → ℕ) : Finset ℝ :=
  (insert 0 (((pool c) ×ˢ (pool c)).image fun p => crossing p.1 p.2)).filter (Critical c)

theorem critical_zero (c : ι → ℕ) : Critical c 0 := ⟨le_rfl, Or.inl rfl⟩

theorem mem_vertices [Nonempty ι] {q : ℝ} {c : ι → ℕ} : q ∈ vertices c ↔ Critical c q := by
  refine ⟨fun h => (mem_filter.mp h).2, fun hc => mem_filter.mpr ⟨?_, hc⟩⟩
  rcases hc.2 with h0 | ⟨d, e, hd, he, hlt⟩
  · exact mem_insert.mpr (Or.inl h0)
  have hd' := mem_of_max hc.1 hd
  have he' := mem_of_max hc.1 he
  have hlo := (left_iff hlt).mp (raw_max hc.1 hd he')
  have hhi := (right_iff hlt).mp (raw_max hc.1 he hd')
  exact mem_insert.mpr (Or.inr (mem_image.mpr
    ⟨(d,e), mem_product.mpr ⟨hd', he'⟩, le_antisymm hhi hlo⟩))

theorem vertices_card (c : ι → ℕ) :
    (vertices c).card ≤ (2 * largest c) ^ 2 + 1 := by
  apply (card_filter_le _ _).trans
  apply (card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply card_image_le.trans
  rw [card_product, sq]
  exact Nat.mul_le_mul (pool_card c) (pool_card c)

theorem max_of_equal [Nonempty ι] {q : ℝ} (hq : 0 ≤ q) {c d e : ι → ℕ}
    (hd : Maximizes q c d) (he : e ∈ pool c) (h : logValue q d = logValue q e) :
    Maximizes q c e := by
  refine ⟨pool_feasible he, ?_⟩
  intro f hf
  exact (hd.2 f hf).trans ((raw_le_iff hq c _ _).mp h.le)

end CoordinateLaws.Optimal
