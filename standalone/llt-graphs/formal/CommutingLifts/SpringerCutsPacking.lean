module
public import CommutingLifts.SpringerCutsProjectors
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Place the projections only at arrivals after gaps and retain the first path
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace SpringerCuts

open Finset
open scoped Classical

namespace Packed

structure Path (a b l : ℕ) where
  pos : ℕ → ℕ
  start : pos 0 = a
  finish : pos l = b
  step : ∀ i, i < l → pos i < pos (i + 1)

variable {a b l : ℕ}

theorem Path.strict (v : Path a b l) {i j : ℕ} (ij : i < j) (jl : j ≤ l) :
    v.pos i < v.pos j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have h := v.step j (by omega)
    by_cases e : i = j
    · exact e ▸ h
    · exact lt_trans (ih (by omega) (by omega)) h

def mask (v : Path a b l) : Finset ℕ :=
  (range l).filter fun i => v.pos i + 1 < v.pos (i+1) ∧ i+1 < l

theorem unique (v : Path a b l) : Set.InjOn (fun i => v.pos (i+1)) (mask v) := by
  intro i hi j hj eq
  rw [mem_coe, mask, mem_filter, mem_range] at hi hj
  rcases lt_trichotomy i j with a | a | a
  · exact (ne_of_lt (v.strict (Nat.succ_lt_succ a) hj.2.2.le) eq).elim
  · exact a
  · exact (ne_of_lt (v.strict (Nat.succ_lt_succ a) hi.2.2.le) eq.symm).elim

def Chosen (v : Path a b l) (j : ℕ) : Prop := ∃ i, i ≤ l ∧ v.pos i = j

def LeftPacked (v : Path a b l) (tie : ℕ → Prop) : Prop :=
  ∀ j, a < j → j+1 < b → tie j → Chosen v (j+1) → Chosen v j

theorem changed_cut (v : Path a b l) {tie : ℕ → Prop} (hv : LeftPacked v tie)
    {i : ℕ} (hi : i ∈ mask v) :
    a + 1 < v.pos (i+1) ∧ v.pos (i+1) < b ∧ ¬tie (v.pos (i+1) - 1) := by
  rw [mask, mem_filter, mem_range] at hi
  have u := v.strict (show 0 < i+1 by omega) hi.2.2.le
  have w := v.strict hi.2.2 (le_refl _)
  rw [v.start] at u
  rw [v.finish] at w
  have m : a ≤ v.pos i := by
    by_cases h : i = 0
    · rw [h, v.start]
    · simpa only [v.start] using (v.strict (show 0 < i by omega) hi.1.le).le
  refine ⟨by omega, w, fun h => ?_⟩
  obtain ⟨j, hj, e⟩ := hv (v.pos (i+1) - 1) (by omega) (by omega)
    h ⟨i+1, hi.2.2.le, by omega⟩
  rcases lt_trichotomy j i with hji | e' | hij
  · have := v.strict hji hi.1.le
    omega
  · subst j
    omega
  · by_cases hj' : j = i+1
    · subst j
      omega
    have := v.strict (show i+1 < j by omega) hj
    omega

def Run (v : Path a b l) (s r : ℕ) : Prop :=
  s + r ≤ l ∧ ∀ i, s ≤ i → i+1 < s+r → v.pos (i+1) = v.pos i + 1

theorem survives (v : Path a b l) {s r : ℕ} (h : Run v s r)
    {i : ℕ} (hi : i ∈ mask v) : i < s ∨ s+r ≤ i+1 := by
  rw [mask, mem_filter] at hi
  by_contra! hn
  have := h.2 i hn.1 hn.2
  omega

def Follows (v w : Path a b l) : Prop :=
  ∀ i ∈ mask v, v.pos (i+1) ≤ w.pos (i+1)

theorem first (v w : Path a b l) (h : Follows v w) {j : ℕ} (hj : j ≤ l) :
    v.pos j ≤ w.pos j := by
  induction j with
  | zero => rw [v.start, w.start]
  | succ j ih =>
    by_cases e : j+1 = l
    · rw [e, v.finish, w.finish]
    by_cases gap : v.pos j+1 < v.pos (j+1)
    · apply h
      rw [mask, mem_filter, mem_range]
      exact ⟨by omega, gap, by omega⟩
    have := ih (by omega)
    have := w.step j (by omega)
    omega

end Packed

end SpringerCuts

end
end CommutingLifts
