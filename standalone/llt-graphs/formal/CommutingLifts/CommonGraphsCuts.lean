module
public import CommutingLifts.CommonGraphsProfile
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# The binary slices as sums of oriented cuts
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommonGraphs

open Equiv Finset Polynomial

namespace Cuts

variable {n : ℕ}

/-- Direct every attack from the earlier to the later vertex. A binary
word with ones at S records precisely the oriented cut leaving S. -/
def graph (A : Attacks n) (S : Finset (Fin n)) : Multi n :=
  ⟨0,fun i j => if i ∈ S ∧ j ∉ S ∧ A i j = true then 1 else 0⟩

def word (S : Finset (Fin n)) : Binary n := fun i => if i ∈ S then 1 else 0
def high (w : Binary n) : Finset (Fin n) := univ.filter fun i => w i = 1

@[simp] theorem high_word (S : Finset (Fin n)) : high (word S) = S := by
  ext i
  by_cases hi : i ∈ S <;> simp [word,high,hi]

@[simp] theorem word_high (w : Binary n) : word (high w) = w := by
  funext i
  simp only [word,high,mem_filter,mem_univ,true_and]
  generalize w i = y
  fin_cases y <;> decide

theorem ones_eq (S : Finset (Fin n)) : ones (word S) = S.card := by
  simp only [ones,word,apply_ite Fin.val,Fin.val_one,Fin.val_zero,sum_boole,
    filter_mem_eq_inter,univ_inter,Nat.cast_id]

theorem inversion (A : Attacks n) (c : Labels n) (S : Finset (Fin n)) :
    inv A c (word S) = (graph A S).score c := by
  simp only [inv,Multi.score,graph,zero_add]
  congr 1
  funext i j
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
    simp [word,hi,hj,show (0 : Fin 2) < 1 from by decide]

def level (n k : ℕ) := univ.powersetCard k (α := Fin n)

@[simp] theorem level_iff {k : ℕ} {S : Finset (Fin n)} :
    S ∈ level n k ↔ S.card = k := by simp [level]

theorem all (A : Attacks n) (c : Labels n) (k : ℕ) :
    slice A c k = ∑ S ∈ level n k, X ^ (graph A S).score c := by
  rw [slice,← sum_filter]
  symm
  refine sum_bij (fun S _ => word S) (fun S h => ?_) (fun S _ T _ e => ?_)
    (fun w h => ?_) (fun S _ => ?_)
  · simpa only [mem_filter,mem_univ,true_and,ones_eq] using (level_iff.mp h)
  · simpa using congrArg high e
  · exact ⟨high w,level_iff.mpr
      (by rw [← ones_eq,word_high]; exact (mem_filter.mp h).2),word_high w⟩
  · rw [inversion]

def edgePairs (s : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (s ×ˢ s).filter fun p => p.1 < p.2

@[simp] theorem in_pairs {s : Finset (Fin n)} {p : Fin n × Fin n} :
    p ∈ edgePairs s ↔ p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 < p.2 := by
  simp [edgePairs,and_assoc]

theorem at_zero (A : Attacks n) (c : Labels n) : slice A c 0 = 1 := by
  have h : level n 0 = {∅} := by ext; simp
  rw [all,h,sum_singleton]
  simp [graph,Multi.score,internal]

theorem at_one (A : Attacks n) (c : Labels n) :
    slice A c 1 = ∑ i : Fin n, X ^ (graph A {i}).score c := by
  rw [all]
  symm
  refine sum_bij (fun i _ => {i}) (by simp) (by simp) ?_ (by simp)
  intro S h
  obtain ⟨i,rfl⟩ := card_eq_one.mp (level_iff.mp h)
  exact ⟨i,mem_univ _,rfl⟩

theorem pair_inj {α : Type*} [LinearOrder α] {x y u v : α} (h : x < y) (k : u < v)
    (e : ({x,y} : Finset α) = {u,v}) : x = u ∧ y = v := by
  have a : x = u ∨ x = v := by simpa using (show x ∈ ({u,v} : Finset α) by rw [← e];simp)
  have b : y = u ∨ y = v := by simpa using (show y ∈ ({u,v} : Finset α) by rw [← e];simp)
  rcases a with rfl|rfl <;> rcases b with rfl|rfl
  · exact (lt_irrefl _ h).elim
  · exact ⟨rfl,rfl⟩
  · exact (lt_asymm h k).elim
  exact (lt_irrefl _ h).elim

theorem at_two (A : Attacks n) (c : Labels n) :
    slice A c 2 = ∑ p ∈ edgePairs univ, X ^ (graph A {p.1,p.2}).score c := by
  rw [all]
  symm
  refine sum_bij (fun p _ => {p.1,p.2}) (fun p h => ?_) (fun p hp u hu e => ?_)
    (fun S h => ?_) (by simp)
  · simp [show p.1 ≠ p.2 from (in_pairs.mp h).2.2.ne]
  · exact Prod.ext (pair_inj (in_pairs.mp hp).2.2 (in_pairs.mp hu).2.2 e).1
      (pair_inj (in_pairs.mp hp).2.2 (in_pairs.mp hu).2.2 e).2
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp (level_iff.mp h)
  rcases lt_or_gt_of_ne hij with e|e
  · exact ⟨(i,j),by simp [e],rfl⟩
  exact ⟨(j,i),by simp [e],insert_comm j i ∅⟩

end Cuts

end CommonGraphs

end
end CommutingLifts
