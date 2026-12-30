import PrimeObstruction.Top

noncomputable section
namespace PrimeObstruction.Series.Word

open Finset Integral
variable {ι : Type*}

def reverse : Signed ι → Signed ι
  | [] => []
  | (x,b)::w => reverse w ++ [(x,!b)]

lemma cancel_letter (x : ι) (b : Bool) (w : Signed ι) :
    series ((x,!b)::(x,b)::w) = series w := by
  cases b
  · exact ((forward x ((x,false)::w)).congr (backward x w) rfl rfl).mpr rfl
  · exact ((backward x ((x,true)::w)).congr (forward x w) rfl rfl).mp rfl

lemma reverse_left (w : Signed ι) : series (reverse w ++ w) = series [] := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rcases i with ⟨x,b⟩
    rw [reverse, List.append_assoc, List.cons_append, List.nil_append, series_append,
      cancel_letter, ← series_append, ih]

lemma part_cancel (v w : Signed ι) (L : Tests ι) :
    part (v ++ reverse w ++ w) L = part v L := by
  unfold part
  rw [List.append_assoc, series_append, reverse_left, prod_right_one]

@[simp] lemma part_empty (L : Tests ι) : part [] L = 0 := by simp [part]

variable [DecidableEq ι] {n m : ℕ} {v w : Signed ι}

lemma part_difference
    (h : ∀ z : List ι, z.length < n → part v (delta z) = part w (delta z))
    {z : List ι} (hz : z.length ≤ n) :
    part (v ++ reverse w) (delta z) = part v (delta z) - part w (delta z) := by
  have hb : Below (part (v ++ reverse w)) n := by
    suffices hs : ∀ k ≤ n, Below (part (v ++ reverse w)) k from hs n le_rfl
    intro k
    induction k with
    | zero => intro _ y hy; omega
    | succ k ih =>
      intro hk y hy
      have e := part_sum (v ++ reverse w) w (ih (by omega)) (z := y) (by omega)
      rw [part_cancel, h y (by omega)] at e
      exact (add_right_cancel (e.symm.trans (zero_add _).symm))
  exact eq_sub_iff_add_eq.mpr
    ((part_sum (v ++ reverse w) w hb hz).symm.trans (part_cancel _ _ _))

lemma part_commutator (hv : Below (part v) n) (hw : Below (part w) m)
    {z : List ι} (hz : z.length ≤ n+m) :
    part (v ++ w ++ reverse (w ++ v)) (delta z) =
      prod (part v) (part w) (delta z) - prod (part w) (part v) (delta z) := by
  have hh (y : List ι) (h : y.length < n+m) :
      part (v++w) (delta y) = part (w++v) (delta y) := by
    rw [part_append, part_append, prod_below hv hw y h,
      prod_below hw hv y (by omega), add_comm (part v _)]
  rw [part_difference hh hz, part_append, part_append]
  ring

end PrimeObstruction.Series.Word
