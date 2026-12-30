module
public import CommutingLifts.SelectionWeight

/-!
# A sweep identity for a family of discrete intervals
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Plane
open Finset
open Fin.Embedding

variable {n l d e : ℕ}

variable {α : Type*} (s : Finset α) (H : α → ℕ) (w : ℕ)

/-- Intervals strictly containing the sweep position. -/
def inside (t : ℕ) := (s.filter fun i => H i < t ∧ t < H i + w).card

/-- The height immediately before the event at t. -/
def live (t : ℕ) := (s.filter fun i => H i < t ∧ t ≤ H i + w).card

private theorem prefix_step (f : ℕ → ℕ) (G : α → ℕ) (hG : Function.Injective G)
    (t : ℕ) (N : ℕ) :
    (∑ k ∈ range (N + (s.filter (fun i => G i = t)).card), f k) =
    (∑ k ∈ range N, f k) + ∑ i ∈ s, if G i = t then f N else 0 := by
  rw [← sum_filter, sum_const, smul_eq_mul]
  have h : (s.filter fun i => G i = t).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    exact hG ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h | h
  · simp [h]
  · simp [h, sum_range_succ]

private theorem filter_size (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ i ∈ s, if p i then 1 else 0 := by simp

private theorem live_before (hw : 0 < w) (t : ℕ) :
    live s H w t = inside s H w t + (s.filter fun i => H i + w = t).card := by
  unfold live inside
  simp only [filter_size, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split_ifs <;> omega

private theorem live_after (hw : 0 < w) (t : ℕ) :
    live s H w (t+1) = inside s H w t + (s.filter fun i => H i = t).card := by
  unfold live inside
  simp only [filter_size, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split_ifs <;> omega

private theorem cut_succ (G : α → ℕ) (f : ℕ → ℕ) (t : ℕ) :
    (∑ i ∈ s, if G i < t+1 then f (G i) else 0) =
    (∑ i ∈ s, if G i < t then f (G i) else 0) +
      ∑ i ∈ s, if G i = t then f t else 0 := by
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : G i = t
  · simp [hi]
  · split_ifs <;> omega

/-- Sweeping a set of intervals of common width. Left events contribute the
height before the rise and right events the height after the fall. -/
theorem sweep (hH : Function.Injective H) (hw : 0 < w) (f : ℕ → ℕ) (T : ℕ) :
    (∑ i ∈ s, if H i < T then f (inside s H w (H i)) else 0) =
    (∑ i ∈ s, if H i+w < T then f (inside s H w (H i+w)) else 0) +
      ∑ k ∈ range (live s H w T), f k := by
  induction T with
  | zero => simp [live]
  | succ t ih =>
    let g := fun y => f (inside s H w y)
    have he : Function.Injective (fun i => H i + w) :=
      fun _ _ h => hH (Nat.add_right_cancel h)
    rw [cut_succ s H g, cut_succ s (fun i => H i + w) g, ih]
    rw [live_before s H w hw t, live_after s H w hw t]
    rw [prefix_step s f (fun i => H i + w) he, prefix_step s f H hH]
    unfold g
    omega

theorem sweep_all (hH : Function.Injective H) (hw : 0 < w) (f : ℕ → ℕ) :
    (∑ i ∈ s, f (inside s H w (H i))) =
      ∑ i ∈ s, f (inside s H w (H i+w)) := by
  let T := (s.sup H) + w + 1
  have h : live s H w T = 0 := by
    rw [live, card_eq_zero, filter_eq_empty_iff]
    intro i hi
    have hx : H i ≤ s.sup H := le_sup hi
    dsimp [T]
    omega
  have hs := sweep s H w hH hw f T
  have hh (i : α) (hi : i ∈ s) : H i + w < T :=
    Nat.lt_succ_of_le (Nat.add_le_add_right (le_sup hi) w)
  rw [h, range_zero, sum_empty, add_zero] at hs
  calc
    _ = ∑ i ∈ s, if H i < T then f (inside s H w (H i)) else 0 :=
      sum_congr rfl fun i hi => (ite_eq_left (by have := hh i hi; omega : H i < T)).symm
    _ = _ := hs
    _ = _ := sum_congr rfl fun i hi => ite_eq_left (hh i hi)

theorem starts_eq (x : Powers n) (s : Finset (Fin n)) (i : Fin n) :
    starts s x i = inside s (height x) n (height x i) := rfl

theorem ends_eq (x : Powers n) (s : Finset (Fin n)) (i : Fin n) :
    ends s x i = inside s (height x) n (height x i + n) := by
  unfold ends inside
  apply congrArg Finset.card
  apply filter_congr
  intro j _
  omega

/-- At cut n only left events with zero exponent have occurred. -/
theorem zero_slots (x : Powers n) (a : Word n l) (f : ℕ → ℕ) :
    (∑ i ∈ free a, if x i = 0 then f (starts (free a) x i) else 0) =
      ∑ k ∈ range (zerosAt x a).card, f k := by
  by_cases hn : 0 < n
  · have hs := sweep (free a) (height x) n (height_injective x) hn f n
    have he : live (free a) (height x) n n = (zerosAt x a).card := by
      simp [live, zerosAt, height_small]
    simp only [he, height_small, Nat.not_lt_of_le (Nat.le_add_left _ _),
      ite_false, sum_const_zero, zero_add] at hs
    exact hs
  · have hf : free a = ∅ := eq_empty_iff_forall_notMem.mpr fun i _ => hn (Nat.zero_lt_of_lt i.isLt)
    simp [zerosAt, hf]

end Plane

end
end CommutingLifts
