module
public import CommutingLifts.CommonGraphsProfile

/-!
# Joining two fresh labels in a binary word
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommonGraphs

open Equiv Finset Polynomial

variable {n : ℕ}

def addTwo {α : Type*} (i j : α) (w : Fin n → α) : Fin (n+2) → α :=
  Fin.cons i (Fin.cons j w)

def tail (A : Attacks (n+2)) : Attacks n := fun i j => A i.succ.succ j.succ.succ

def cut (c : Labels n) (joined : Bool) : Labels (n+2) :=
  addTwo 0 (if joined then 0 else 1) (fun i => c i + 2)

def Multi.tail (G : Multi (n+2)) : Multi n :=
  ⟨G.loops,fun i j => G.edge i.succ.succ j.succ.succ⟩

theorem internal_cut (c : Labels n) (b : Bool) (E : Fin (n+2) → Fin (n+2) → ℕ) :
    internal (cut c b) E =
    (if b then E 0 1 else 0) + internal c (fun i j => E i.succ.succ j.succ.succ) := by
  unfold internal cut addTwo
  simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Fin.succ_lt_succ_iff,
    Fin.not_lt_zero,false_and,
    Nat.add_right_cancel_iff,ite_false,zero_add]
  cases b <;> simp [Fin.succ_zero_eq_one]

theorem Multi.score_cut (c : Labels n) (b : Bool) (G : Multi (n+2)) :
    G.score (cut c b) = (if b then G.edge 0 1 else 0) + G.tail.score c := by
  unfold score
  rw [internal_cut,add_left_comm]
  rfl

theorem ones_addTwo (i j : Fin 2) (w : Binary n) :
    ones (addTwo i j w) = i.val + j.val + ones w := by
  simp [ones,addTwo,Fin.sum_univ_succ,add_assoc]

theorem inv_addTwo (A : Attacks (n+2)) (ha : A 0 1 = true)
    (c : Labels n) (b : Bool) (i j : Fin 2) (w : Binary n) :
    inv A (cut c b) (addTwo i j w) =
      (if b ∧ j < i then 1 else 0) + inv (tail A) c w := by
  rw [inv,internal_cut]
  unfold inv
  cases b <;> simp [tail,addTwo,ha] <;> rfl

theorem binary_cons {M : Type*} [AddCommMonoid M] (f : Binary (n+1) → M) :
    ∑ w, f w = ∑ i : Fin 2, ∑ w : Binary n, f (Fin.cons i w) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Fin 2)) f,
    Fintype.sum_prod_type]
  rfl

theorem two_sums {M : Type*} [AddCommMonoid M] (f : Binary (n+2) → M) :
    ∑ w, f w = ∑ i : Fin 2, ∑ j : Fin 2, ∑ w : Binary n, f (addTwo i j w) := by
  rw [binary_cons]
  exact sum_congr rfl fun _ _ => binary_cons _

theorem slice_step (A : Attacks (n+2)) (ha : A 0 1 = true)
    (c : Labels n) (k : ℕ) :
    slice A (cut c true) (k+1) - slice A (cut c false) (k+1) =
      (X-1) * slice (tail A) c k := by
  unfold slice
  rw [two_sums,two_sums]
  simp only [Fin.sum_univ_two,ones_addTwo,inv_addTwo _ ha]
  have rev (x y z t t' : ℤ[X]) :
      x + y + (t + z) - (x + y + (t' + z)) = t - t' := by ring
  simp only [Bool.false_eq_true,false_and,ite_false,true_and,lt_self_iff_false,
    show ¬(1:Fin 2) < 0 by decide,show (0:Fin 2) < 1 by decide,ite_true,
    zero_add,rev,Fin.val_one,Fin.val_zero,add_zero]
  rw [← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro w _
  simp only [Nat.add_comm 1 (ones w),Nat.add_right_cancel_iff]
  split
  · rw [pow_add,pow_one]
    ring
  simp

theorem profile_step (A : Attacks (n+2)) (ha : A 0 1 = true)
    (c : Labels n) (k : ℕ) (hk : k ≠ 0) :
    profile A (k+1) (cut c true) - profile A (k+1) (cut c false) =
      (X-1) * profile (tail A) k c := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  simp only [profile,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
  rw [sub_sub_sub_comm,slice_step A ha,slice_step A ha,mul_sub]
  rfl

end CommonGraphs

end
end CommutingLifts
