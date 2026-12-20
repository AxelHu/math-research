import TangentChains.Inward

/-! Active forms suffice on all translates by the contact line.
Padding by zero keeps the original index type and cardinal bound. -/

noncomputable section
namespace TangentChains

open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {p q : E} {F : ι → E →ₗ[ℝ] ℝ} {h : E →ₗ[ℝ] ℝ}

def active (F : ι → E →ₗ[ℝ] ℝ) (p : E) (i : ι) : E →ₗ[ℝ] ℝ :=
  if F i p = 0 then F i else 0

theorem active_zero (F : ι → E →ₗ[ℝ] ℝ) (p : E) (i : ι) : active F p i p = 0 := by
  unfold active
  split
  · assumption
  rfl

theorem active_positive {i : ι} (h : 0 < active F p i q) : active F p i = F i := by
  by_cases he : F i p = 0
  · exact if_pos he
  rw [active,if_neg he,LinearMap.zero_apply] at h
  exact h.false.elim

theorem PositiveCover.vanish (hy : PositiveCover K F h) (hh : h ∈ DualPos K)
    (hp : p ∈ K) (hf : ∀ i, F i p ≤ 0) : h p = 0 := by
  rcases (hh p hp).eq_or_lt with he|he
  · exact he.symm
  obtain ⟨i,hi⟩ := hy _ hp he
  exact (hi.not_ge (hf i)).elim

theorem PositiveCover.to_active [Finite ι] (hy : PositiveCover K F h)
    (hc : ConeHyp K) (hp : p ∈ K) (hf : ∀ i, F i p ≤ 0)
    (he : h p = 0) : PositiveCover K (active F p) h := by
  intro x hx hh
  obtain ⟨t,ht⟩ := (Set.finite_range (fun i => F i x / (-F i p))).bddAbove
  let r := max 0 t
  obtain ⟨i,hi⟩ := hy _ (hc.add hx (hc.scale (le_max_left 0 t) hp))
    (by simpa [he] using hh)
  change 0 < F i (x + r • p) at hi
  rw [map_add,map_smul,smul_eq_mul] at hi
  rcases (hf i).eq_or_lt with hz|hz
  · exact ⟨i,by simpa [active,hz] using hi⟩
  have hu : F i x / (-F i p) ≤ r :=
    (ht (Set.mem_range_self i)).trans (le_max_right _ _)
  have hw := (div_le_iff₀ (neg_pos.mpr hz)).mp hu
  linarith only [hi,hw]

end TangentChains
