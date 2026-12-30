module
public import CommutingLifts.IntervalSweep
public import CommutingLifts.SelectionEdges
public import Mathlib.Data.Fintype.BigOperators

/-!
# The two counts for an added letter
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Plane
open Finset
open Fin.Embedding

variable {n l d e : ℕ}

/-- A test function on the contributions in y-degree. -/
def inventory (n l d : ℕ) (f : ℕ → ℕ) :=
  ∑ x ∈ compositions n d, ∑ w : Word n l, f (score x w)

def budget (n l d : ℕ) (f : ℕ → ℕ) :=
  ∑ x ∈ compositions n d, ∑ w : Word n l,
    ∑ k ∈ range (zerosAt x w).card, f (score x w + k)

private theorem split_back (x : Powers n) (f : ℕ → ℕ) :
    (∑ w : Word n (l+1), f (score x w)) =
    ∑ w : Word n l, ∑ i ∈ free w, f (score x w + ends (free w) x i) := by
  rw [← Equiv.sum_comp (byLast n l) (fun w => f (score x w)), Fintype.sum_sigma]
  apply sum_congr rfl
  intro w _
  simp only [byLast, Equiv.coe_fn_mk, score_last]
  exact Finset.sum_attach (free w) (fun i => f (score x w + ends (free w) x i))

private theorem split_front (x : Powers n) (f : ℕ → ℕ) :
    (∑ w : Word n (l+1), f (score x w)) =
    ∑ w : Word n l, ∑ i ∈ free w, f (score (raiseAt x i 1) w +
      starts (free w) (raiseAt x i 1) i) := by
  rw [← Equiv.sum_comp (byFirst n l) (fun w => f (score x w)), Fintype.sum_sigma]
  apply sum_congr rfl
  intro w _
  simp only [byFirst, Equiv.coe_fn_mk, score_first]
  exact Finset.sum_attach (free w) (fun i => f (score (raiseAt x i 1) w +
    starts (free w) (raiseAt x i 1) i))

private theorem slots (x : Powers n) (w : Word n l) (f : ℕ → ℕ) :
    (∑ i ∈ free w, f (score x w + ends (free w) x i)) =
    (∑ k ∈ range (zerosAt x w).card, f (score x w + k)) +
    ∑ i ∈ free w, if x i = 0 then 0 else f (score x w + starts (free w) x i) := by
  by_cases hn : 0 < n
  · have he := sweep_all (free w) (height x) n (height_injective x) hn (fun k => f (score x w + k))
    have hz := zero_slots x w (fun k => f (score x w + k))
    rw [← hz]
    simp only [ends_eq, starts_eq]
    rw [← he, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    split <;> simp
  · have hf : free w = ∅ := eq_empty_iff_forall_notMem.mpr fun i _ => hn (Nat.zero_lt_of_lt i.isLt)
    simp [zerosAt, hf]

private theorem shift_slots (i : Fin n) (f : Powers n → ℕ) (d : ℕ) :
    (∑ x ∈ compositions n d, f (raiseAt x i 1)) =
      ∑ x ∈ compositions n (d+1), if x i = 0 then 0 else f x := by
  rw [sum_ite, sum_const_zero, zero_add]
  refine sum_bij (fun x _ => raiseAt x i 1) ?_ ?_ ?_ (by intros; rfl)
  · intro x hx
    rw [mem_filter, mem_compositions, weight_raise, mem_compositions.mp hx]
    exact ⟨rfl, by simp⟩
  · intro x _ y _ h
    funext j
    exact Nat.add_right_cancel (congrFun h j)
  · intro y hy
    obtain ⟨hy, hi⟩ := mem_filter.mp hy
    let x := Function.update y i (y i - 1)
    have he : raiseAt x i 1 = y := by
      funext j
      by_cases h : j = i
      · subst j; simp [x]; omega
      · simp [x, h]
    have hx := weight_raise x i 1
    rw [he, mem_compositions.mp hy] at hx
    exact ⟨x, mem_compositions.mpr (by omega), he⟩

private def rest (n l d : ℕ) (f : ℕ → ℕ) :=
  ∑ x ∈ compositions n d, ∑ w : Word n l, ∑ i ∈ free w,
    if x i = 0 then 0 else f (score x w + starts (free w) x i)

private theorem split_slots (n l d : ℕ) (f : ℕ → ℕ) :
    inventory n (l+1) d f = budget n l d f + rest n l d f := by
  simp only [inventory, split_back, slots, sum_add_distrib, budget, rest]

private theorem rest_next (n l d : ℕ) (f : ℕ → ℕ) :
    rest n l (d+1) f = inventory n (l+1) d f := by
  unfold rest inventory
  simp only [split_front]
  rw [sum_comm, sum_comm (s := compositions n d)]
  apply sum_congr rfl
  intro w _
  rw [sum_comm, sum_comm (s := compositions n d)]
  apply sum_congr rfl
  intro i _
  exact (shift_slots i (fun y => f (score y w + starts (free w) y i)) d).symm

private theorem rest_zero (n l : ℕ) (f : ℕ → ℕ) : rest n l 0 f = 0 := by
  unfold rest
  refine sum_eq_zero fun x hx => sum_eq_zero fun w _ => sum_eq_zero fun i _ => ?_
  have hx0 := mem_compositions.mp hx
  have hi : x i ≤ weight x := single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [ite_eq_left (by omega : x i = 0)]

theorem inventory_next (n l d : ℕ) (f : ℕ → ℕ) :
    inventory n (l+1) d f = ∑ t ∈ range (d+1), budget n l t f := by
  induction d with
  | zero => rw [split_slots, rest_zero, add_zero, sum_range_one]
  | succ d ih => rw [split_slots, rest_next, ih, add_comm, sum_range_succ _ (d+1)]

end Plane

end
end CommutingLifts
