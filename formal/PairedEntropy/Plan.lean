import PairedEntropy.Information

/-! Pair disjoint spatial increments with consecutive increments of several unrelated angular filtrations. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles Real
open scoped Classical

namespace PairedEntropy


def visits (l m : ℕ) := range l ×ˢ range m

theorem visit_count (l m : ℕ) : (visits l m).card = l*m := by
  simp [visits]

theorem visit {l m : ℕ} {v : ℕ × ℕ} :
    v ∈ visits l m ↔ v.1 < l ∧ v.2 < m := by
  simp [visits]

structure Plan (l m J : ℕ) where
  atStep : ℕ × ℕ → ℕ
  bound : ∀ v ∈ visits l m, atStep v < J
  inj : Set.InjOn atStep ↑(visits l m)

variable {l m J : ℕ}

namespace Plan

variable (A : Plan l m J)

def paired := (visits l m).image A.atStep

theorem card : A.paired.card = l*m := by
  rw [paired,card_image_iff.mpr A.inj,visit_count]

theorem within : A.paired ⊆ range J := by
  intro i hi
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
  exact mem_range.mpr (A.bound _ hv)

include A in
theorem length : l*m ≤ J := by
  simpa only [A.card,card_range] using card_le_card A.within

theorem charge (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ v ∈ visits l m, f (A.atStep v)) ≤ ∑ i ∈ range J, f i := by
  rw [← sum_image A.inj]
  exact sum_le_sum_of_subset_of_nonneg A.within fun i _ _ => hf i

theorem skipped (f : ℕ → ℝ) {D : ℝ} (hf : ∀ i < J, f i ≤ D) :
    (∑ i ∈ range J, f i) - ((J:ℝ) - ↑(l*m:ℕ))*D ≤ ∑ v ∈ visits l m, f (A.atStep v) := by
  have h : (∑ i ∈ (range J) \ A.paired, f i) ≤ ((J:ℝ)-↑(l*m:ℕ))*D := by
    have hh := sum_le_sum (s:=(range J) \ A.paired) (fun i hi =>
      hf i (mem_range.mp (mem_sdiff.mp hi).1))
    rwa [sum_const, nsmul_eq_mul,card_sdiff_of_subset A.within,card_range,A.card,
      Nat.cast_sub A.length] at hh
  rw [← sum_sdiff A.within, ← sum_image A.inj]
  exact sub_le_iff_le_add.mpr ((add_comm _ _).le.trans (add_le_add le_rfl h))

/-- Number angular blocks from zero. For l=L−4 and J=(L−1)m the
spatial index in the manuscript is m+atStep v = Lm−(v₁+2)m−v₂. -/
def reversed (l m : ℕ) : Plan l m ((l+3)*m) where
  atStep v := (l+1)*m - (v.1*m + v.2)
  bound v hv := by
    have hm := (visit.mp hv).2
    rw [add_mul,add_mul]
    omega
  inj := by
    intro u hu v hv he
    obtain ⟨hi,hj⟩ := visit.mp hu
    obtain ⟨hp,hq⟩ := visit.mp hv
    have h₁ := slot_lt hi hj
    have h₂ := slot_lt hp hq
    dsimp at he
    rw [Nat.succ_mul] at he
    obtain ⟨ha,hb⟩ := two_slots hj hq (show u.1*m + u.2 = v.1*m + v.2 by omega)
    exact Prod.ext ha hb

end Plan
end PairedEntropy
