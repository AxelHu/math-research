import CutOverlaps.HistoryUniform

/-! Alternate a prescribed pair with an independently resampled block.
The prescribed steps can include entire targets, so no test is made
at an internal prefix of a target. The clock counts letters. -/
noncomputable section
open Set MobiusOverlaps.Cuts HolomorphicOverlaps HolomorphicOverlaps.History
  AnalyticOverlaps.Guard
open scoped Classical
namespace CutOverlaps.History
open Components Slots

variable {k ℓ m : ℕ}

structure Timing (k ℓ m : ℕ) where
  start : ℕ → ℕ
  head : 0 < start 0
  gap : ∀ i < k, start i + ℓ < start (i+1)
  finish : start k = m

def marks (k : ℕ) := (Finset.range k).image (fun i => 2*i+1)

theorem marks_card (k : ℕ) : (marks k).card = k := by
  have hi : Function.Injective (fun i : ℕ => 2*i+1) := fun i j e => by dsimp at e; omega
  rw [marks, Finset.card_image_of_injective _ hi, Finset.card_range]

theorem marks_sub (k : ℕ) : marks k ⊆ Finset.range (2*k+1) := by
  intro n h
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
  rw [Finset.mem_range] at hi ⊢
  omega

theorem odd_mem {i : ℕ} (h : i < k) : 2*i+1 ∈ marks k :=
  Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr h, rfl⟩

theorem even_out (i k : ℕ) : 2*i ∉ marks k := by
  intro h
  obtain ⟨j,_,e⟩ := Finset.mem_image.mp h
  omega

theorem parity (n : ℕ) : ∃ i, n = 2*i ∨ n = 2*i+1 := ⟨n/2,by omega⟩

namespace Timing

variable (t : Timing k ℓ m)

def previous (i : ℕ) := if i = 0 then 0 else t.start (i-1)+ℓ

@[simp] theorem previous_zero : t.previous 0 = 0 := by simp [previous]

@[simp] theorem previous_succ (i : ℕ) : t.previous (i+1) = t.start i + ℓ := by
  simp [previous]

theorem before {i : ℕ} (hi : i ≤ k) : t.previous i < t.start i := by
  cases i with
  | zero => simpa only [previous_zero] using t.head
  | succ i => rw [previous_succ]; exact t.gap i hi

theorem ordered {i j : ℕ} (hi : i < j) (hj : j ≤ k) : t.start i + ℓ < t.start j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have step := t.gap j (by omega)
    rcases (Nat.lt_succ_iff.mp hi).lt_or_eq with lt|eq
    · have := ih lt (by omega)
      omega
    · rwa [eq]

theorem start_mono {i j : ℕ} (hi : i ≤ j) (hj : j ≤ k) : t.start i ≤ t.start j := by
  rcases hi.eq_or_lt with e|h
  · rw [e]
  · have := t.ordered h hj
    omega

def atStep (j : ℕ) := if j%2 = 0 then t.previous (j/2) else t.start (j/2)

def duration (j : ℕ) := t.atStep (j+1) - t.atStep j

@[simp] theorem even_step (i : ℕ) : t.atStep (2*i) = t.previous i := by
  rw [atStep, if_pos (by omega), show 2*i/2 = i by omega]

@[simp] theorem odd_step (i : ℕ) : t.atStep (2*i+1) = t.start i := by
  rw [atStep, if_neg (by omega), show (2*i+1)/2 = i by omega]

@[simp] theorem end_step (i : ℕ) : t.atStep (2*i+1+1) = t.start i+ℓ := by
  rw [show 2*i+1+1 = 2*(i+1) by omega, even_step, previous_succ]

@[simp] theorem odd_duration (i : ℕ) : t.duration (2*i+1) = ℓ := by
  rw [duration, end_step, odd_step, Nat.add_sub_cancel_left]

@[simp] theorem even_duration (i : ℕ) : t.duration (2*i) = t.start i - t.previous i := by
  rw [duration,odd_step,even_step]

theorem increase (hℓ : 0 < ℓ) (j : ℕ) (hj : j < 2*k+1) : t.atStep j < t.atStep (j+1) := by
  obtain ⟨i,rfl|rfl⟩ := parity j
  · rw [even_step,odd_step]
    exact t.before (by omega)
  · rw [odd_step,end_step]
    omega

@[simp] theorem initial : t.atStep 0 = 0 := by simpa using t.even_step 0

@[simp] theorem terminal : t.atStep (2*k+1) = m := (t.odd_step k).trans t.finish

theorem clock (hℓ : 0 < ℓ) : Clock (2*k+1) t.atStep t.duration := by
  refine ⟨t.initial, fun j hj => ?_⟩
  rw [duration, Nat.add_sub_of_le (t.increase hℓ j hj).le]

end Timing
end CutOverlaps.History
