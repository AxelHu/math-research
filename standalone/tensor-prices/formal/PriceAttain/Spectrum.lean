module

public import PriceAttain.Sum

/-! Sufficiency of the numerical condition for each alphabet size. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Attain

open PhasePrices.Polar PhasePrices.Witt.Path Finset
open scoped Classical

variable {K : Type*} [Field K] {X : Type*} [Fintype X] {m d n r p a : ℕ}

open PhasePrices.Spectrum

variable [NeZero a]

/-- Numerical hypothesis in the sharp degree theorem. -/
def Possible (p a m r n : ℕ) [NeZero a] : Prop :=
  r ≤ n ∧ ∃ d, 2 ≤ d ∧ d ≤ r ∧ n ≡ d [MOD p-1] ∧
    (n ≤ upper p a d ∨ (2 ≤ m ∧ n ≤ d + p^a - 1))

theorem possible_iff [NeZero m] :
    Possible p a m r n ↔ r ≤ n ∧ ∃ d, 2 ≤ d ∧ d ≤ r ∧ n ≡ d [MOD p-1] ∧
      n ≤ if m = 1 then upper p a d else max (upper p a d) (d + p^a - 1) := by
  unfold Possible
  by_cases h : m = 1
  · simp [h]
  have hm : 2 ≤ m := by have := NeZero.pos m; omega
  simp [h,hm,le_max_iff]

theorem Possible.clip (h : Possible p a m r n) : Possible p a (min m 2) r n := by
  obtain ⟨hn,d,hd,hdr,he,hu⟩ := h
  refine ⟨hn,d,hd,hdr,he,?_⟩
  simpa using hu

variable [hp : Fact p.Prime]

theorem Possible.bound (h : Possible p a m r n) :
    n ≤ max (upper p a r) (r + p^a - 1) := by
  obtain ⟨_,d,_,hd,_,hu⟩ := h
  rw [le_max_iff]
  rcases hu with h|⟨_,h⟩
  · exact Or.inl (h.trans ((strict_upper hp.out.pos a).monotone hd))
  exact Or.inr (by omega)

variable [Fintype K] [CharP K p] [NeZero m]

theorem realize (ha : Fintype.card K = p^a) (h : Possible p a m r n) :
    Realized K p m r n := by
  obtain ⟨hn,d,hd,hdr,he,hu⟩ := h
  have hr : 2 ≤ r := hd.trans hdr
  rcases hn.eq_or_lt with h | h
  · subst n
    exact equal_orders hr
  apply attain hr h.le
  rcases hu with hu|⟨hm,hu⟩
  · exact prepared_scalar ha hd (by omega) hdr he hu
  exact prepared_color hm ha hd (by omega) hdr he hu

end PhasePrices.Attain
