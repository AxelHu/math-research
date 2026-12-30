module
public import CommutingLifts.DoublePassNet

/-!
# Arbitrarily long runs of two slots and exact boundary counts
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace DoublePass

open scoped Classical

open Module

universe u v

structure Sheet where
  ordered : ℕ → ℕ → ℕ
  symmetric : ℕ → ℕ

/-- Only the triangle 0 ≤ i ≤ j ≤ R+1 is used. -/
def Sheet.next (R : ℕ) (t : Sheet) : Sheet where
  ordered
    | 0, _ | _, 0 => 0
    | i+1, j+1 =>
      t.ordered (R+1) (R+1) + t.ordered i (R+1) + t.ordered j (R+1) +
      t.ordered i j + t.symmetric R - t.ordered R R
  symmetric
    | 0 => 0
    | i+1 => t.symmetric (R+1) + t.ordered i (R+1) + t.symmetric i

structure State (K : Type u) [Field K] (R : ℕ) where
  V : Type v
  [add : AddCommGroup V]
  [mod : Module K V]
  [fin : FiniteDimensional K V]
  board : Board K V R

attribute [instance] State.add State.mod State.fin

namespace State

variable {K : Type u} [Field K] {R : ℕ} (P : State.{u,v} K R)

def next : State.{u,v} K R where
  V := P.board.Next
  board := P.board.step

def valid (s : Sheet) : Prop :=
  (∀ i j, i ≤ j → j ≤ R+1 → s.ordered i j = P.board.net i j) ∧
  (∀ i, i ≤ R+1 → s.symmetric i = P.board.g i)

def balanced : Prop := P.board.I ∧ P.board.II ∧ P.board.III

variable [CharZero K]

theorem advance {s : Sheet} (hp : P.balanced) (hs : P.valid s) :
    P.next.balanced ∧ P.next.valid (s.next R) := by
  obtain ⟨hI,hII,hIII⟩ := hp
  obtain ⟨h,g⟩ := hs
  refine ⟨P.board.preserve hI hII hIII, ?_, ?_⟩
  · intro i j hij hj
    change _ = P.board.step.net i j
    cases i with
    | zero => simp [Sheet.next,Board.net,Board.base_zero]
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        have he := P.board.transition hI hII hIII (i := i) (j := j) (by omega) (by omega)
        simp only [Sheet.next, h (R+1) (R+1) le_rfl le_rfl, h i (R+1) (by omega) le_rfl,
          h j (R+1) (by omega) le_rfl, h i j (by omega) (by omega), g R (by omega),
          h R R le_rfl (by omega)]
        omega
  · intro i hi
    change _ = P.board.step.g i
    cases i with
    | zero => simp [Sheet.next,Board.g_zero]
    | succ i =>
      simp only [Sheet.next, g (R+1) le_rfl, h i (R+1) (by omega) le_rfl,
        g i (by omega), Board.net_end, P.board.symmetric (i := i) (by omega)]

theorem run {s : Sheet} (hp : P.balanced) (hs : P.valid s) (k : ℕ) :
    (next^[k] P).balanced ∧ (next^[k] P).valid ((Sheet.next R)^[k] s) := by
  induction k with
  | zero => exact ⟨hp,hs⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' (Sheet.next R)]
    exact (next^[k] P).advance ih.1 ih.2

theorem boundary {s : Sheet} (hp : P.balanced) (hs : P.valid s) (k : ℕ)
    {i : ℕ} (hi : i ≤ R+1) :
    ((Sheet.next R)^[k] s).ordered i (R+1) = (next^[k] P).board.u i (R+1) ∧
    ((Sheet.next R)^[k] s).symmetric i = (next^[k] P).board.g i := by
  have h := (P.run hp hs k).2
  exact ⟨(h.1 i (R+1) hi le_rfl).trans (Board.net_end _ _), h.2 i hi⟩

end State

end DoublePass

end
end CommutingLifts
