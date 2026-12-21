import CutOverlaps.SparseEndpoint

noncomputable section

/-! A deterministic partition of a prefix. One segment
is prescribed at each tested starting position. -/

open Finset MobiusOverlaps.Cuts
namespace CutOverlaps.Dictionary

structure Layout (N n m : ℕ) (S : Finset ℕ) where
  pos : ℕ → ℕ
  len : Fin m → ℕ
  zero : pos 0 = 0
  next : ∀ j : Fin m, pos (j.val+1) = pos j.val + len j
  last : pos m = N
  short : ∀ j, n ≤ len j
  long : ∀ j, len j ≤ 2*n
  pick : ℕ → Fin m
  atTest : ∀ i ∈ S, pos (pick i).val = i
  tested : ∀ i ∈ S, len (pick i) = n
  early : ∀ i ∈ S, 2*i ≤ N

namespace Layout

variable {A : Type*} {N n m : ℕ} {S : Finset ℕ} (a : Layout N n m S)

theorem inj : Set.InjOn a.pick S :=
  fun i hi j hj eq => (a.atTest i hi).symm.trans ((congrArg (fun k => a.pos k.val) eq).trans
    (a.atTest j hj))

theorem begins (j : ℕ) (hj : j ≤ m) :
    a.pos j = ∑ k : Fin m, if k.val < j then a.len k else 0 := by
  induction j with
  | zero => simp [a.zero]
  | succ j ih =>
    let u : Fin m := ⟨j,hj⟩
    have step : a.pos (j+1) = a.pos j + a.len u := a.next u
    have eq (k : Fin m) :
        (if k.val < j+1 then a.len k else 0) =
          (if k.val < j then a.len k else 0) + if k = u then a.len k else 0 := by
      by_cases h : k = u
      · subst k
        simp [u]
      have ne : k.val ≠ j := fun e => h (Fin.ext e)
      rw [if_neg h,add_zero]
      simp only [show k.val < j+1 ↔ k.val < j by omega]
    simp only [step,ih (by omega),eq,sum_add_distrib]
    simp

theorem total : ∑ k : Fin m, a.len k = N := by
  simpa only [a.last,Fin.isLt,if_true] using (a.begins m le_rfl).symm

theorem inside (j : Fin m) : a.pos j.val + a.len j ≤ N := by
  rw [←a.next,a.begins _ j.isLt]
  refine le_trans ?_ a.total.le
  exact sum_le_sum fun k _ => by split <;> omega

def part (j : Fin m) (x : Path A) := block (a.pos j.val) (a.len j) x

theorem join {x y : Path A} {r s : ℕ} (pre : block 0 r x = block 0 r y)
    (seg : block r s x = block r s y) : block 0 (r+s) x = block 0 (r+s) y := by
  funext i
  by_cases h : i.val < r
  · exact congrFun pre ⟨i.val,h⟩
  have e := congrFun seg ⟨i.val-r,by omega⟩
  change x ((r:ℤ)+((i.val-r:ℕ):ℤ)) = y ((r:ℤ)+((i.val-r:ℕ):ℤ)) at e
  rw [show (r:ℤ)+((i.val-r:ℕ):ℤ) = (0:ℤ)+i.val by omega] at e
  exact e

theorem complete (x y : Path A) :
    (∀ j, a.part j x = a.part j y) ↔ block 0 N x = block 0 N y := by
  refine ⟨fun eq => ?_,fun eq j => Components.subword (a.inside j) eq⟩
  have read (r : ℕ) (hr : r ≤ m) : block 0 (a.pos r) x = block 0 (a.pos r) y := by
    induction r with
    | zero =>
      rw [a.zero]
      exact Subsingleton.elim _ _
    | succ r ih =>
      let j : Fin m := ⟨r,hr⟩
      rw [show a.pos (r+1) = a.pos r + a.len j from a.next j]
      exact join (ih (by omega)) (eq j)
  exact (congrArg (fun r => block 0 r x = block 0 r y) a.last).mp (read m le_rfl)

end Layout
end CutOverlaps.Dictionary

/-! Split each superblock into three consecutive
intervals of lengths n+offset, n and 2n-offset.
All lengths belong to [n,2n]. -/

open Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Divide
open Lags

variable {n m : ℕ} (u : Draws.Space n m)

def digit (k : ℕ) := if h : k < 2*m then (u ⟨k,h⟩).val else 0

def cut (j : ℕ) :=
  4*n*(j/3) + (j%3)*n + if j%3 = 0 then 0 else digit u (j/3)

theorem first (k : ℕ) : cut u (3*k) = 4*n*k := by
  simp [cut]

theorem second (k : ℕ) : cut u (3*k+1) = 4*n*k+n+digit u k := by
  simp [cut,show (3*k+1)/3 = k by omega,show (3*k+1)%3 = 1 by omega]

theorem third (k : ℕ) : cut u (3*k+2) = 4*n*k+2*n+digit u k := by
  simp [cut,show (3*k+2)/3 = k by omega,show (3*k+2)%3 = 2 by omega]

theorem step (j : ℕ) :
    cut u j + n ≤ cut u (j+1) ∧ cut u (j+1) ≤ cut u j + 2*n := by
  let k := j/3
  have hk : j/3 = k := rfl
  have bound : digit u k ≤ n := by
    unfold digit
    split
    · exact Nat.le_of_lt (Fin.isLt _)
    omega
  rcases show j = 3*k ∨ j = 3*k+1 ∨ j = 3*k+2 by omega with h|h|h
  · rw [h,first,second]
    omega
  · rw [h,second,third]
    omega
  rw [h,third,show 3*k+2+1=3*(k+1) by omega,first,Nat.mul_succ]
  omega

def selectTest (hm : 0 < m) (i : ℕ) : Fin (6*m) :=
  if h : ∃ k, Draws.start u k = i then ⟨3*h.choose.val+1,by omega⟩ else ⟨0,by omega⟩

theorem atStart (hm : 0 < m) (k : Fin m) :
    (selectTest u hm (Draws.start u k)).val = 3*k.val+1 := by
  have h : ∃ j, Draws.start u j = Draws.start u k := ⟨k,rfl⟩
  rw [selectTest,dif_pos h]
  simp only [(Draws.decode h.choose_spec).1]

def layout (hm : 0 < m) : Layout (8*n*m) n (6*m) (Draws.samples u) where
  pos := cut u
  len j := cut u (j.val+1) - cut u j.val
  zero := by simp [cut]
  next j := (Nat.add_sub_of_le (show cut u j.val ≤ cut u (j.val+1) by
    have h := step u j.val
    omega)).symm
  last := by rw [show 6*m = 3*(2*m) by omega,first]; ring
  short j := by have h := step u j.val; omega
  long j := by have h := step u j.val; omega
  pick := selectTest u hm
  atTest := by
    intro i hi
    obtain ⟨k,_,rfl⟩ := mem_image.mp hi
    rw [atStart,second]
    simp only [Draws.start,Draws.slot,digit,dif_pos (show k.val < 2*m by omega)]
  tested := by
    intro i hi
    obtain ⟨k,_,rfl⟩ := mem_image.mp hi
    rw [atStart,second,third]
    omega
  early := by
    intro i hi
    obtain ⟨k,_,rfl⟩ := mem_image.mp hi
    have h := Nat.mul_le_mul_left (4*n) (show k.val+1 ≤ m from k.isLt)
    unfold Draws.start
    nlinarith only [h,(u (Draws.slot k)).isLt,Nat.zero_le n]

end CutOverlaps.Dictionary.Divide
