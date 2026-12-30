module
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Data.Fintype.Prod

/-!
# The three comparisons and the sum over a pair of vertices
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

open Matrix
variable {K I : Type*} [CommRing K] [Fintype I] [LinearOrder I]

/-- A comparison between opposite vertices of a six-edge diagram. -/
inductive Sign
  | lt | eq | gt
  deriving DecidableEq, Repr

namespace Sign

def flip : Sign → Sign
  | lt => gt
  | eq => eq
  | gt => lt

@[simp] lemma flip_flip (s : Sign) : s.flip.flip = s := by cases s <;> rfl

def cmp (x : I × I) : Sign := if x.1 < x.2 then lt else if x.1 = x.2 then eq else gt

omit [Fintype I] in
lemma cmp_swap (x : I × I) : cmp x.swap = (cmp x).flip := by
  rcases lt_trichotomy x.1 x.2 with h|h|h
  · simp [cmp,h,not_lt.mpr h.le,ne_of_gt h,flip]
  · simp [cmp,h,flip]
  · simp [cmp,h,not_lt.mpr h.le,ne_of_gt h,flip]

variable (I) in
def pairs (s : Sign) : Finset (I × I) := Finset.univ.filter (fun x => cmp x = s)

lemma mem_pairs {s : Sign} {x : I × I} : x ∈ pairs I s ↔ cmp x = s := by
  simp [pairs]

lemma mem_eq {x : I × I} : x ∈ pairs I eq ↔ x.1 = x.2 := by
  rw [mem_pairs]
  unfold cmp
  split_ifs with hl he
  · simp [ne_of_lt hl]
  · simp [he]
  · simp [he]

lemma mem_lt {x : I × I} : x ∈ pairs I lt ↔ x.1 < x.2 := by
  rw [mem_pairs]
  unfold cmp
  split_ifs <;> simp_all

lemma sum_eq (f : I × I → K) : (∑ x ∈ pairs I eq, f x) = ∑ i, f (i,i) := by
  symm
  refine Finset.sum_bij (fun i _ => (i,i)) (fun i _ => mem_eq.mpr rfl) ?_ ?_ (fun _ _ => rfl)
  · intro i _ j _ he
    exact congrArg Prod.fst he
  · intro x hx
    exact ⟨x.1,Finset.mem_univ _,Prod.ext rfl (mem_eq.mp hx)⟩

lemma sum_swap (s : Sign) (f : I × I → K) :
    (∑ x ∈ pairs I s, f x) = ∑ y ∈ pairs I s.flip, f y.swap := by
  refine Finset.sum_bij' (fun x _ => x.swap) (fun y _ => y.swap) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_pairs,cmp_swap,mem_pairs.mp hx]
  · intro y hy
    rw [mem_pairs,cmp_swap,mem_pairs.mp hy,flip_flip]
  · intro _ _;rfl
  · intro _ _;rfl
  · intro _ _;rfl

lemma sum_three (f : I × I → K) :
    (∑ x ∈ pairs I lt, f x) + (∑ x ∈ pairs I eq, f x) +
      (∑ x ∈ pairs I gt, f x) = ∑ i, ∑ j, f (i,j) := by
  rw [← Fintype.sum_prod_type]
  simp only [pairs, Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  cases h : cmp x <;> simp

end Sign

end
end CommutingLifts
