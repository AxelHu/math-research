module

public import PriceSpectrum.Order

/-! Cyclic carries with a prescribed positive final multiset. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Spectrum

open Finset
open scoped Fin.NatCast

variable {a p d s : ℕ} [NeZero a]

/-- Reduction of an arbitrary positive multiset. -/
theorem normal (hp : 1 < p) (M : Fin a → ℕ) (hm : 0 < size M) :
    ∃ N, 0 < size N ∧ Same p N M ∧ ∀ i, N i < p := by
  by_cases h : ∀ i, M i < p
  · exact ⟨M, hm, Nat.ModEq.refl _, h⟩
  push Not at h
  obtain ⟨j,hj⟩ := h
  obtain ⟨U,rfl⟩ := peel hj
  obtain ⟨N,hn,hn',ht⟩ := normal hp (U + mark (j+1) 1) (by simp)
  exact ⟨N,hn,hn'.trans (by simpa using split_same hp U (j+1)),ht⟩
termination_by size M
decreasing_by subst_vars; simp [hp]

variable {M N : Fin a → ℕ}

/-- If the two multisets differ, at least one carry preserves all required lower bounds. -/
theorem carryable (hp : 1 < p) (hn : 0 < size N) (h : Same p N M)
    (hle : ∀ i, value p N i ≤ value p M i) (hne : M ≠ N) :
    ∃ j, p ≤ M j ∧ value p N (j+1) < value p M (j+1) := by
  by_contra! hc
  have : ∃ i, value p N i < value p M i := by
    by_contra! hh
    exact hne (values_determine hp fun i => le_antisymm (hh i) (hle i))
  obtain ⟨i,hi⟩ := this
  have all : ∀ j, value p N j < value p M j := by
    apply back_cycle (P := fun i => value p N i < value p M i) _ hi
    intro j hj
    have hz : M j < p := lt_of_not_ge fun he => hj.not_ge (hc j he)
    have e := Nat.mul_le_mul_left p (step_gap (h.all hp (j+1)) hj)
    rw [mul_add, value_succ hp,value_succ hp,mul_comm p (p^a-1)] at e
    have := Nat.mul_lt_mul_of_pos_left hz (by have := power_pos hp a; omega : 0 < p^a-1)
    omega
  have hb : ∀ j, M j < p := fun j => lt_of_not_ge fun he => (all (j+1)).not_ge (hc j he)
  have := digit_limit p hb i
  have := step_gap (h.all hp i) hi
  have := value_ge hp.le N i
  omega

theorem one_carry (hp : 1 < p) (hn : 0 < size N) (h : Same p N M)
    (hle : ∀ i, value p N i ≤ value p M i) (hne : M ≠ N) :
    ∃ i T, M = T + mark (i-1) p ∧ Same p N (T + mark i 1) ∧
      ∀ j, value p N j ≤ value p (T+mark i 1) j := by
  obtain ⟨j,hj,hg⟩ := carryable hp hn h hle hne
  obtain ⟨T,rfl⟩ := peel hj
  refine ⟨j+1,T,by simp, h.trans (by simpa using (split_same hp T (j+1)).symm), ?_⟩
  intro k
  have hh := hle k
  have hs := split_mark hp (j+1) k
  rw [add_sub_cancel_right] at hs
  by_cases hk : k = j+1
  · subst k
    have hw := step_gap (h.all hp (j+1)) hg
    rw [value_add, hs, mark_self] at hw
    rw [value_add]
    omega
  · rw [value_add, hs, mark,ite_eq_right hk, add_zero] at hh
    rwa [value_add]

end PhasePrices.Spectrum
