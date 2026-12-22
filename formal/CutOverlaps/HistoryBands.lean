import CutOverlaps.HistoryDecode

/-! State maps are needed at target ends and within the intervening
guards, never inside a target. Every selected slot has a full block
of padding to its left in the current guard. -/
noncomputable section
open Set MobiusOverlaps.Cuts HolomorphicOverlaps HolomorphicOverlaps.History
  AnalyticOverlaps.Guard
open scoped Classical
namespace CutOverlaps.History
open Components Slots

variable {ℓ r a K l n s m k : ℕ} {A : Type*}

def Allowed (n s l d : ℕ) : Prop :=
  d = 0 ∨ d = spanLength n s (l+2) ∨
    ∃ i < l+1, i*s+n ≤ d ∧ d ≤ (i+1)*s

def Eligible (n s l ℓ b : ℕ) : Prop :=
  ∃ i < l+1, i*s+n+ℓ ≤ b ∧ b+ℓ ≤ (i+1)*s

theorem Eligible.left {b : ℕ} (h : Eligible n s l ℓ b) : Allowed n s l b := by
  obtain ⟨i,hi,lo,lt⟩ := h
  exact .inr (.inr ⟨i,hi,by omega,by omega⟩)

theorem Eligible.right {b : ℕ} (h : Eligible n s l ℓ b) : Allowed n s l (b+ℓ) := by
  obtain ⟨i,hi,lo,lt⟩ := h
  exact .inr (.inr ⟨i,hi,by omega,lt⟩)

theorem Allowed.bounded {d : ℕ} (h : Allowed n s l d) : d ≤ spanLength n s (l+2) := by
  rcases h with rfl|rfl|⟨i,hi,_,up⟩
  · omega
  · exact le_rfl
  · apply up.trans
    rw [spanLength,show l+2-1=l+1 by omega]
    exact (Nat.mul_le_mul_right s hi).trans (Nat.le_add_left _ _)

theorem Eligible.common {b : ℕ} (h : Eligible n s l ℓ b) {x y : Path A}
    (guards : ∀ i < l+1, block (i*s+n) (s-n) x = block (i*s+n) (s-n) y) :
    block b ℓ x = block b ℓ y := by
  obtain ⟨i,hi,lo,lt⟩ := h
  rw [Nat.succ_mul] at lt
  exact spelling fun j hj ht => letter (guards i hi) (by omega) (by omega)

theorem selected {j : Fin (slots a K l)} (h : j ∈ guardSlots a K l)
    (hℓ : 0 < ℓ) (hr : 0 < r) (hn : n = a*rawLength ℓ r) (hs : s = (K+1)*n) :
    Eligible n s l ℓ (offset ℓ r j) := by
  obtain ⟨pair,_,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨lo,hi⟩ := interior_after_skip a (rawLength ℓ r) K l pair
    (padding hℓ hr).2.1 (padding hℓ hr).2.2.le
  subst s n
  refine ⟨pair.1.val,pair.1.isLt,?_,?_⟩
  · rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc] at lo
    exact lo
  · rw [Nat.mul_assoc, Nat.mul_assoc] at hi
    exact hi

structure Tracks (n s l : ℕ) (t : Timing k ℓ m) : Prop where
  length : m = spanLength n s (l+2)
  eligible : ∀ i : Fin k, Eligible n s l ℓ (t.start i.val)

theorem Tracks.allowed {t : Timing k ℓ m} (h : Tracks n s l t)
    (j : ℕ) (hj : j ≤ 2*k+1) : Allowed n s l (t.atStep j) := by
  obtain ⟨i,rfl|rfl⟩ := parity j
  · rw [Timing.even_step]
    cases i with
    | zero => rw [Timing.previous_zero]; exact .inl rfl
    | succ i =>
      rw [Timing.previous_succ]
      exact (h.eligible ⟨i,by omega⟩).right
  · rw [Timing.odd_step]
    by_cases hi : i < k
    · exact (h.eligible ⟨i,hi⟩).left
    rw [show i = k by omega, t.finish]
    exact .inr (.inl h.length)

theorem tracked {S : Finset (Fin (slots a K l))} (hS : S ⊆ guardSlots a K l)
    (hm : 0 < slots a K l) (hℓ : 0 < ℓ) (hr : 0 < r)
    (hn : n = a*rawLength ℓ r) (hs : s = (K+1)*n) :
    Tracks n s l (timing S hm hℓ hr) := by
  refine ⟨by rw [hs,hn,slots_length], ?_⟩
  intro i
  rw [timing_at]
  exact selected (hS (index S i).property) hℓ hr hn hs

end CutOverlaps.History
