module
public import CommutingLifts.Pairs

/-!
# The two diagrams with six directed edges
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

open Matrix
variable {K I : Type*} [Field K] [Fintype I] [LinearOrder I]

/-- Two triangles or one hexagon. The last two edges end in the
opposite order when the shape is a hexagon. -/
inductive Shape
  | T | H
  deriving DecidableEq, Repr

open Shape Sign

def lastPair (d : Shape) (x : I × I) : I × I :=
  match d with
  | T => x
  | H => x.swap

def weight (d : Shape) (A B C D E F : Matrix I I K) (x y z : I × I) :=
  A x.1 y.1 * B y.1 z.1 * C z.1 (lastPair d x).1 *
  D x.2 y.2 * E y.2 z.2 * F z.2 (lastPair d x).2

def walk (d : Shape) (A B C D E F : Matrix I I K) (s t u : Sign) :=
  ∑ x ∈ pairs I s, ∑ y ∈ pairs I t, ∑ z ∈ pairs I u, weight d A B C D E F x y z

variable (A B C D E F : Matrix I I K) (s t u : Sign)

private lemma cycle_sum (f : I × I → I × I → I × I → K) :
    (∑ x ∈ pairs I s, ∑ y ∈ pairs I t, ∑ z ∈ pairs I u, f x y z) =
     ∑ y ∈ pairs I t, ∑ z ∈ pairs I u, ∑ x ∈ pairs I s, f x y z := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_comm]

theorem walk_T : walk T A B C D E F s t u = walk T B C A E F D t u s := by
  unfold walk
  rw [cycle_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ =>
    Finset.sum_congr rfl fun x _ => ?_
  simp only [weight,lastPair]
  ac_rfl

theorem walk_H : walk H A B C D E F s t u = walk H B C D E F A t u s.flip := by
  unfold walk
  rw [cycle_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  rw [sum_swap]
  apply Finset.sum_congr rfl
  intro x _
  simp only [weight,lastPair,Prod.fst_swap,Prod.snd_swap]
  ac_rfl

theorem walk_exchange :
    walk T A B C D E F s t u = walk T D E F A B C s.flip t.flip u.flip := by
  unfold walk
  rw [sum_swap]
  apply Finset.sum_congr rfl
  intro x _
  rw [sum_swap]
  apply Finset.sum_congr rfl
  intro y _
  rw [sum_swap]
  apply Finset.sum_congr rfl
  intro z _
  simp only [weight,lastPair,Prod.fst_swap,Prod.snd_swap]
  ac_rfl

theorem walk_cut : walk H A B C D E F eq t u = walk T A B C D E F eq t u := by
  unfold walk
  rw [sum_eq,sum_eq]
  rfl

theorem walk_parallel :
    walk T A B C D E F eq eq u = walk T D B C A E F eq eq u := by
  unfold walk
  rw [sum_eq,sum_eq]
  apply Finset.sum_congr rfl
  intro x _
  rw [sum_eq,sum_eq]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  simp only [weight,lastPair]
  ac_rfl

end
end CommutingLifts
