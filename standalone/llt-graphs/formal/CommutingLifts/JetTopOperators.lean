module
public import CommutingLifts.JetTopProfile
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Group.Pi.Lemmas

/-!
# Coefficient arrays and elementary symmetric differential operators
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace JetTop

open Finset
open scoped Classical

abbrev Multi := ℕ → ℕ
abbrev ArrayOf (K : Type*) := Multi → K
variable {K : Type*}

def bump (i k : ℕ) : Multi := fun j => if j = i then k else 0
def mark (s : Finset ℕ) : Multi := fun i => if i ∈ s then 1 else 0
def lower (i k : ℕ) (F : ArrayOf K) : ArrayOf K :=
  fun a => F (a + bump i k)

lemma bump_add (i a b : ℕ) : bump i (a+b) = bump i a + bump i b := by
  funext j
  by_cases e : j = i <;> simp [bump, e]

lemma lower_add (i a b : ℕ) (F : ArrayOf K) :
    lower i (a+b) F = lower i a (lower i b F) := by
  funext x
  simp [lower, bump_add, add_assoc]

@[simp] lemma lower_zero (i : ℕ) (F : ArrayOf K) : lower i 0 F = F := by
  have he : bump i 0 = 0 := by ext; simp [bump]
  funext x
  simp [lower, he]

lemma mark_insert {s : Finset ℕ} {i : ℕ} (hi : i ∉ s) :
    mark (insert i s) = mark s + bump i 1 := by
  funext j
  by_cases e : j = i <;> simp [bump, mark, e, hi]

variable [AddCommGroup K]

/-- Coefficient of z^d in the action of the product of (1 + z x_i). -/
def elem (s : Finset ℕ) (d : ℕ) (F : ArrayOf K) : ArrayOf K :=
  fun a => ∑ u ∈ s.powerset, if u.card = d then F (a + mark u) else 0

lemma elem_lower (s : Finset ℕ) (d i k : ℕ) (F : ArrayOf K) :
    elem s d (lower i k F) = lower i k (elem s d F) := by
  funext a
  simp [elem, lower, add_right_comm]

@[simp] lemma lower_vanish (i k : ℕ) :
    lower i k (0 : ArrayOf K) = 0 := rfl

@[simp] lemma elem_vanish (s : Finset ℕ) (d : ℕ) :
    elem s d (0 : ArrayOf K) = 0 := by
  funext a
  simp [elem]

lemma lower_more (F : ArrayOf K) (i : ℕ) {k d : ℕ}
    (hk : lower i k F = 0) (hd : k ≤ d) : lower i d F = 0 := by
  rw [← Nat.sub_add_cancel hd, lower_add, hk, lower_vanish]

lemma lower_union (i k : ℕ) (F G : ArrayOf K) :
    lower i k (F + G) = lower i k F + lower i k G := rfl

@[simp] lemma elem_const (s : Finset ℕ) (F : ArrayOf K) :
    elem s 0 F = F := by
  have he : mark ∅ = 0 := by ext; simp [mark]
  funext a
  simp [elem, he]

lemma elem_high (s : Finset ℕ) (F : ArrayOf K) {d : ℕ} (hd : s.card < d) :
    elem s d F = 0 := by
  funext a
  apply sum_eq_zero
  intro u hu
  exact ite_eq_right (ne_of_lt (lt_of_le_of_lt (card_le_card (mem_powerset.mp hu)) hd))

lemma elem_insert (s : Finset ℕ) {i : ℕ} (hi : i ∉ s)
    (d : ℕ) (F : ArrayOf K) :
    elem (insert i s) (d+1) F = elem s (d+1) F + lower i 1 (elem s d F) := by
  have hnot : ∀ u ∈ s.powerset, i ∉ u :=
    fun _ hu h => hi ((mem_powerset.mp hu) h)
  have dis : Disjoint s.powerset (s.powerset.image (insert i)) := by
    refine disjoint_left.mpr ?_
    intro u hu h
    obtain ⟨v, _, rfl⟩ := mem_image.mp h
    exact hnot _ hu (mem_insert_self _ _)
  have inj : Set.InjOn (insert i) (s.powerset : Set (Finset ℕ)) := by
    intro u hu v hv e
    simpa [hnot u hu, hnot v hv] using congrArg (fun w : Finset ℕ => w.erase i) e
  funext a
  simp only [elem, Pi.add_apply, lower, powerset_insert, sum_union dis, sum_image inj]
  congr 1
  apply sum_congr rfl
  intro u hu
  rw [card_insert_of_notMem (hnot u hu), mark_insert (hnot u hu)]
  simp [add_assoc, add_comm (mark u)]

end JetTop

end
end CommutingLifts
