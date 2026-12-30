module

public import PriceSpectrum.Refine

/-! Refinement order for powers on a circle. The empty multiset is a separate class. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Spectrum

open Finset
open scoped Fin.NatCast

variable {a p d s : ℕ} [NeZero a]

abbrev Marks (a : ℕ) := Fin a → ℕ

structure Above (p : ℕ) (M N : Marks a) : Prop where
  same : Same p N M
  bound : ∀ i, value p N i ≤ value p M i
  empty : size N = 0 → size M = 0

variable {M N R S : Marks a}

omit [NeZero a] in
@[simp] theorem size_zero : size (0 : Marks a) = 0 := by simp [size]

omit [NeZero a] in
theorem eq_zero_of_size (h : size M = 0) : M = 0 := by
  funext i
  exact (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h i (mem_univ _)

@[simp] theorem value_zero (p : ℕ) (i : Fin a) : value p 0 i = 0 := by simp [value_eq]

theorem Same.add (h : Same p M N) (g : Same p R S) : Same p (M+R) (N+S) := by
  rw [Same,value_add,value_add]
  exact Nat.ModEq.add h g

theorem Above.refl (p : ℕ) (M : Marks a) : Above p M M :=
  ⟨Nat.ModEq.refl _,fun _ => le_rfl,id⟩

theorem Above.trans (h : Above p M N) (g : Above p N R) : Above p M R :=
  ⟨g.same.trans h.same,fun i => (g.bound i).trans (h.bound i),h.empty ∘ g.empty⟩

theorem Above.add (h : Above p M N) (g : Above p R S) : Above p (M+R) (N+S) := by
  refine ⟨h.same.add g.same, fun i => ?_, fun he => ?_⟩
  · simp only [value_add]
    exact Nat.add_le_add (h.bound i) (g.bound i)
  · rw [size_add] at he
    rw [size_add,h.empty (by omega),g.empty (by omega)]

theorem above_split (hp : 1 < p) (i : Fin a) :
    Above p (mark (i-1) p) (mark i 1) := by
  refine ⟨by simpa using split_same hp 0 i,fun j => ?_,by simp⟩
  rw [split_mark hp]
  omega

theorem Above.reduce (h : Above p M N) (hp : 1 < p) (hne : M ≠ N) :
    ∃ i T, M = T + mark (i-1) p ∧ Above p (T + mark i 1) N := by
  have hn : 0 < size N := by
    by_contra! hc
    have hz := Nat.eq_zero_of_le_zero hc
    exact hne ((eq_zero_of_size (h.empty hz)).trans (eq_zero_of_size hz).symm)
  obtain ⟨i,T,he,hs,hl⟩ := one_carry hp hn h.same h.bound hne
  exact ⟨i,T,he,hs,hl,fun e => by omega⟩

theorem Above.pos (h : Above p M N) (hp : 1 < p) (hn : 0 < size N) : 0 < size M := by
  by_contra! hc
  have he := h.bound 0
  rw [eq_zero_of_size (Nat.eq_zero_of_le_zero hc),value_zero] at he
  have := value_ge hp.le N 0
  omega

theorem Above.lift (h : Above p M N) (hp : 1 < p) (f : N = R + mark i 1)
    (hg : value p N i < value p M i) : Above p M (R + mark (i-1) p) := by
  subst N
  refine ⟨(split_same hp R i).symm.trans h.same,fun j => ?_,by simp [Nat.ne_of_gt hp.pos]⟩
  by_cases hj : j = i
  · subst j
    have t := step_gap (h.same.all hp i) hg
    rw [value_add,split_mark hp,mark_self,← add_assoc,← value_add]
    exact t
  · simpa only [value_add,split_mark hp, mark,ite_eq_right hj,add_zero] using h.bound j

end PhasePrices.Spectrum
