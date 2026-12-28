module
public import CommutingLifts.ModularDefectTwins

/-!
# The change in a word's weight under interchange of the two letters
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ModularDefect

open Finset Module
open scoped Classical

open Cumulants Equiv

namespace Board

variable {n m : ℕ} {W : Board (Fin n)} {a b j : Fin n} {U : Finset (Fin n)}
    {L : Type*} [LinearOrder L]


theorem tail_contribution (U : Finset (Fin n)) (a : Fin n) (w : Fin n → L) :
    (∑ e : Fin n × Fin n, if e.2 = a ∧ e.1 ∈ U ∧ w a < w e.1 then 1 else 0) =
      above U w (w a) := by
  rw [Fintype.sum_prod_type,above]
  trans ∑ i : Fin n, if i ∈ U then (if w a < w i then 1 else 0) else 0
  · apply sum_congr rfl
    intro x _
    rw [sum_eq_single_of_mem a (mem_univ _)]
    · simp [ite_and]
    intro y _ hy
    simp [hy]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]

theorem twins_total (h : Twins W a b j U) (w : Fin n → L) :
    W.inversions w = (W.twinPart a b).score w +
      (if w b < w a then 1 else 0) + above U w (w a) := by
  have t (e : Fin n × Fin n) :
      (if w e.2 < w e.1 then W e.1 e.2 else 0) =
      (if w e.2 < w e.1 then W.twinPart a b e.1 e.2 else 0) +
      (if e = (a,b) then (if w b < w a then 1 else 0) else 0) +
      (if e.2 = a ∧ e.1 ∈ U ∧ w a < w e.1 then 1 else 0) := by
    rw [h.split]
    rcases e with ⟨x,y⟩
    simp only [Prod.mk.injEq]
    grind
  rw [h.score_eq,score]
  simp_rw [t]
  rw [sum_add_distrib,sum_add_distrib,tail_contribution]
  simp [score]

def between (U : Finset (Fin n)) (w : Fin n → L) (l r : L) :=
  ∑ x ∈ U, if l < w x ∧ w x ≤ r then 1 else 0

theorem between_eq (U : Finset (Fin n)) (w : Fin n → L) {l r : L} (hle : l ≤ r) :
    above U w l = above U w r + between U w l r := by
  unfold above between
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  split_ifs <;> grind

theorem lower_upper (h : Twins W a b j U) (w : Fin n → L) (hw : w a < w b) :
    W.inversions w + 1 = W.inversions (w ∘ swap a b) + between U w (w a) (w b) := by
  rw [twins_total h,twins_total h,twin_score,above_swap h,
      Function.comp_apply,Function.comp_apply,swap_apply_left,swap_apply_right,
      ite_eq_left hw,ite_eq_right hw.not_gt,between_eq U w hw.le]
  omega

theorem inc {i j : Fin n} (h : i < j) (he : W i j = 0) (w : Fin n → L) :
    (W.addEdge i j).inversions w = W.inversions w + if w j < w i then 1 else 0 := by
  refine inv_change _ _ _ _ ?_ h
  intro x y
  unfold addEdge
  by_cases e : x = i ∧ y = j
  · obtain ⟨rfl,rfl⟩ := e
    simp [he]
  simp [e]

end Board

end ModularDefect

end
end CommutingLifts
