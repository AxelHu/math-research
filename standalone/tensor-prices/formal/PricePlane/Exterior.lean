module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Signed incidence matrices on the Boolean lattice

The ambient Fock space has one basis vector for each subset of the
ordered index set. These are the ordinary exterior basis vectors,
including the vacuum and the full set. All anticommutators are proved
entry by entry, without assumptions on an abstract exterior algebra.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane

open Matrix

variable {I : Type*} [LinearOrder I]

abbrev Fock (I : Type*) := Matrix (Finset I) (Finset I) ℂ

def parity (i : I) (s : Finset I) : ℂ := (-1) ^ (s.filter (· < i)).card

theorem parity_insert (i j : I) {s : Finset I} (hj : j ∉ s) :
    parity i (insert j s) = if j < i then -parity i s else parity i s := by
  have h : j ∉ s.filter (· < i) := by simp [hj]
  unfold parity
  rw [Finset.filter_insert]
  split <;> simp [Finset.card_insert_of_notMem h,pow_succ]

theorem parity_erase (i j : I) {s : Finset I} (hj : j ∈ s) :
    parity i (s.erase j) = if j < i then -parity i s else parity i s := by
  have h := parity_insert i j (Finset.notMem_erase j s)
  rw [Finset.insert_erase hj] at h
  split_ifs at h ⊢ <;> simp [h]

@[simp] theorem parity_square (i : I) (s : Finset I) : parity i s * parity i s = 1 := by
  unfold parity
  rw [← mul_pow]
  simp

@[simp] theorem parity_star (i : I) (s : Finset I) : star (parity i s) = parity i s := by
  simp [parity]

/-- Left exterior multiplication by the i-th basis vector. -/
def create (i : I) : Fock I :=
  Matrix.of fun t s => if i ∈ s then 0 else if t = insert i s then parity i s else 0

/-- Contraction by the i-th dual basis vector. -/
def remove (i : I) : Fock I :=
  Matrix.of fun t s => if i ∈ s then (if t = s.erase i then parity i s else 0) else 0

@[simp] theorem create_adj (i : I) : (create i)ᴴ = remove i := by
  ext t s
  rw [conjTranspose_apply,create,remove,of_apply,of_apply]
  by_cases hs : i ∈ s
  · by_cases he : t = s.erase i
    · subst t
      simp [hs,parity_erase _ _ hs]
    · have hn : s ≠ insert i t ∨ i ∈ t := by
        by_cases ht : i ∈ t
        · exact Or.inr ht
        · left
          intro h
          exact he (by rw [h, Finset.erase_insert ht])
      rcases hn with hn|hn <;> simp [hs,he,hn]
  · have hn : s ≠ insert i t := fun he => hs (he ▸ Finset.mem_insert_self i t)
    simp [hs,hn]

@[simp] theorem remove_adj (i : I) : (remove i)ᴴ = create i := by
  rw [← create_adj,conjTranspose_conjTranspose]

variable [Fintype I]

theorem mul_create (M : Fock I) (i : I) (t s : Finset I) :
    (M * create i) t s = if i ∈ s then 0 else M t (insert i s) * parity i s := by
  by_cases hs : i ∈ s <;> simp [Matrix.mul_apply,create,hs,mul_ite]

theorem mul_remove (M : Fock I) (i : I) (t s : Finset I) :
    (M * remove i) t s = if i ∈ s then M t (s.erase i) * parity i s else 0 := by
  by_cases hs : i ∈ s <;> simp [Matrix.mul_apply,remove,hs,mul_ite]

theorem create_create (i j : I) :
    create i * create j + create j * create i = 0 := by
  ext t s
  rw [Matrix.add_apply,mul_create,mul_create,Matrix.zero_apply]
  by_cases hi : i ∈ s
  · simp [create,hi]
  by_cases hj : j ∈ s
  · simp [create,hj]
  rcases lt_trichotomy i j with h|rfl|h
  · simp [create,hi,hj,h.ne,h.ne',parity_insert _ _ hi,parity_insert _ _ hj,
      h,not_lt.mpr h.le,Finset.insert_comm i j]
    split <;> ring
  · simp [create,hi]
  · simp [create,hi,hj,h.ne,h.ne',parity_insert _ _ hi,parity_insert _ _ hj,
      h,not_lt.mpr h.le,Finset.insert_comm i j]
    split <;> ring

theorem remove_remove (i j : I) :
    remove i * remove j + remove j * remove i = 0 := by
  simpa using congrArg Matrix.conjTranspose (create_create j i)

theorem remove_create (i j : I) :
    remove i * create j + create j * remove i = if i = j then 1 else 0 := by
  ext t s
  rw [Matrix.add_apply,mul_create,mul_remove]
  by_cases he : i = j
  · subst j
    by_cases hi : i ∈ s
    · simp [create,hi,parity_erase _ _ hi,Matrix.one_apply]
    · simp [remove,hi,parity_insert _ _ hi,Matrix.one_apply]
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s
    · simp [hi,hj,create,he,Ne.symm he]
    rw [ite_eq_right hj,ite_eq_left hi]
    simp only [remove,create,of_apply,Finset.mem_insert,Finset.mem_erase,he,
      hi,hj,Finset.erase_insert_of_ne (Ne.symm he),parity_insert _ _ hj,parity_erase _ _ hi]
    rcases lt_or_gt_of_ne he with h|h
    · simp [h,not_lt.mpr h.le]
      split <;> ring
    · simp [h,not_lt.mpr h.le]
      split <;> ring
  · simp [hi,he,remove]

end PhasePrices.Plane
