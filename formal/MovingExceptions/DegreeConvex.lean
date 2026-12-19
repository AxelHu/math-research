import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! Degree counts for a primitive common generator. In particular the
extension by zero to negative degrees is convex for at least two variables. -/
namespace MovingExceptions.Generator
open Finset

def M (i : ℕ) (d : ℤ) : ℕ := if d < 0 then 0 else Nat.multichoose i d.toNat

@[simp] theorem M_nat (i d : ℕ) : M i d = Nat.multichoose i d := by
  simp [M]

theorem pascal (i : ℕ) (d : ℤ) : M (i+1) d = M i d + M (i+1) (d-1) := by
  rcases lt_trichotomy d 0 with h|h|h
  · simp [M,h,show d-1 < 0 by omega]
  · subst d
    simp [M]
  · obtain ⟨a,ha⟩ : ∃ a : ℕ, d = ↑(a+1 : ℕ) := ⟨(d-1).toNat,by omega⟩
    rw [ha,show (↑(a+1 : ℕ) : ℤ)-1 = a by omega,M_nat,M_nat,M_nat]
    exact Nat.multichoose_succ_succ i a

theorem next (i : ℕ) (d : ℤ) :
    2 * M (i+2) d ≤ M (i+2) (d+1) + M (i+2) (d-1) := by
  have he := pascal (i+1) (d+1)
  have hf := pascal i (d+1)
  rw [add_sub_cancel_right] at he hf
  have hg := pascal (i+1) d
  simp only [Nat.add_assoc,Nat.reduceAdd] at he hg
  omega

theorem spaced (i : ℕ) (d : ℤ) (step : ℕ) :
    2 * M (i+2) d ≤ M (i+2) (d+step) + M (i+2) (d-step) := by
  let f (a : ℕ) := M (i+2) (d+a) + M (i+2) (d-a)
  have grow (a : ℕ) : f a ≤ f (a+1) := by
    induction a with
    | zero =>
      simpa [f,two_mul] using next i d
    | succ a ih =>
      have hp := next i (d + ↑(a+1:ℕ))
      have hm := next i (d - ↑(a+1:ℕ))
      rw [show d + ↑(a+1:ℕ) + 1 = d + ↑(a+2:ℕ) by omega,
        show d + ↑(a+1:ℕ) - 1 = d + ↑a by omega] at hp
      rw [show d - ↑(a+1:ℕ) + 1 = d - ↑a by omega,
        show d - ↑(a+1:ℕ) - 1 = d - ↑(a+2:ℕ) by omega] at hm
      unfold f at ih ⊢
      simp only [Nat.add_assoc,Nat.reduceAdd] at *
      omega
  have he := monotone_nat_of_le_succ grow (Nat.zero_le step)
  simpa [f,two_mul] using he

def loss (b v e : ℕ) := Nat.multichoose (b+v) e - Nat.multichoose b e

theorem loss_add (b v e : ℕ) : loss b v (e+1) + Nat.multichoose b (e+1) =
    Nat.multichoose (b+v) (e+1) := by
  apply Nat.sub_add_cancel
  induction v with
  | zero => simp
  | succ v ih =>
    rw [← Nat.add_assoc,Nat.multichoose_succ_succ]
    exact ih.trans (Nat.le_add_right _ _)

theorem loss_next (b v e : ℕ) :
    loss b (v+1) (e+1) = loss b v (e+1) + Nat.multichoose (b+v+1) e := by
  have he := loss_add b (v+1) e
  rw [← Nat.add_assoc,Nat.multichoose_succ_succ] at he
  have hf := loss_add b v e
  omega

theorem loss_convex (b v e : ℕ) : 2 * loss b v (e+2) ≤ loss b v (e+1) + loss b v (e+3) := by
  induction v with
  | zero => simp [loss]
  | succ v ih =>
    rw [loss_next,loss_next,loss_next]
    have hh : 2 * Nat.multichoose (b+v+1) (e+1) ≤
        Nat.multichoose (b+v+1) e + Nat.multichoose (b+v+1) (e+2) := by
      cases b+v with
      | zero => simp
      | succ i =>
        have ht := next i (↑(e+1:ℕ))
        rw [show (↑(e+1:ℕ) : ℤ) + 1 = ↑(e+2:ℕ) by omega,
          show (↑(e+1:ℕ) : ℤ) - 1 = ↑e by omega,M_nat,M_nat,M_nat] at ht
        exact ht.trans_eq (Nat.add_comm _ _)
    simp only [Nat.add_assoc,Nat.reduceAdd] at *
    omega

end MovingExceptions.Generator
