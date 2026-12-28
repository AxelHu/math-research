module
public import CommutingLifts.CollisionsRectCrop

/-!
# Predecessors in a bounded rectangle are precisely all interlacing partitions
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Alternant
open Finset Equiv Matrix MvPolynomial
open scoped Classical

namespace Rect

variable {n b c d r : ℕ} {R : Type*} [CommRing R]


variable {v : Shape b c}

theorem predecessor (hv : Valid (n+1) v) (a : Fin n → ℕ)
    (ha : a ∈ interlaces (crop (n+1) v)) :
    ∃ u : Shape b c, Valid n u ∧ Step u v ∧ crop n u = a := by
  let f (i : ℕ) := if h : i < n then a ⟨i,h⟩ else 0
  have h (i : ℕ) : width v (i+1) ≤ f i ∧ f i ≤ width v i := by
    by_cases hi : i < n
    · rw [show f i = a ⟨i,hi⟩ from dite_eq_left hi]
      exact (between _ _).mp ha ⟨i,hi⟩
    · rw [show f i = 0 from dite_eq_right hi,hv.2 (i+1) (by omega)]
      exact ⟨le_rfl,Nat.zero_le _⟩
  let u : Shape b c := fun i => ⟨f i.val,Nat.lt_succ_of_le
    ((h i.val).2.trans (width_bound v i.val))⟩
  have hu (i : ℕ) : width u i = f i := by
    by_cases hi : i < b
    · exact dite_eq_left hi
    · have hv := fits_height v le_rfl i (not_lt.mp hi)
      exact (fits_height u le_rfl i (not_lt.mp hi)).trans
        (Nat.eq_zero_of_le_zero ((h i).2.trans_eq hv)).symm
  have hs : Step u v := by
    refine ⟨fun i => ?_,fun i j hij => ?_⟩
    · exact (h i.val).2.trans_eq (width_fin _ _)
    · have ht : i.val + 1 ≤ j.val := hij
      exact (width_fin v j).symm.trans_le ((width_mono v hv.1 ht).trans (h i.val).1)
  refine ⟨u,⟨hs.lower,fun i hi => (hu i).trans (dite_eq_right (not_lt.mpr hi))⟩,hs,?_⟩
  exact funext fun i => (hu i.val).trans (dite_eq_left i.isLt)

theorem legal_zero : Valid n (0 : Shape b c) := by
  refine ⟨fun _ _ _ => le_rfl,?_⟩
  intro i _
  simp [width]

theorem walk_valid (x : Fin n → R) (hv : walk b c x 0 v ≠ 0) : Valid n v := by
  induction n generalizing v with
  | zero =>
    rw [no_steps,Matrix.one_apply] at hv
    have h : (0 : Shape b c) = v := Classical.byContradiction fun h => hv (ite_eq_right h)
    rw [← h]
    exact legal_zero
  | succ n ih =>
    rw [snoc,Matrix.mul_apply] at hv
    obtain ⟨u,_,hu⟩ := exists_ne_zero_of_sum_ne_zero hv
    have hs : Step u v := by
      by_contra h
      exact hu (by rw [strip,Matrix.of_apply,ite_eq_right h,mul_zero])
    exact hs.valid (ih _ (left_ne_zero_of_mul hu)).2

theorem restrict_walk (x : Fin (n+1) → R) :
    walk b c x 0 v =
    ∑ u ∈ univ.filter (fun u => Valid n u ∧ Step u v),
      walk b c (x ∘ Fin.castSucc) 0 u * x (Fin.last n) ^ (area v - area u) := by
  rw [snoc,Matrix.mul_apply,sum_filter]
  apply sum_congr rfl
  intro u _
  by_cases h : Step u v
  · rw [strip,Matrix.of_apply,ite_eq_left h]
    by_cases hu : Valid n u
    · rw [ite_eq_left (And.intro hu h)]
    · rw [ite_eq_right (fun z => hu z.1),not_ne_iff.mp (mt (walk_valid _) hu),zero_mul]
  · rw [strip,Matrix.of_apply,ite_eq_right h,mul_zero,ite_eq_right (fun z => h z.2)]

end Rect

end Collisions

end
end CommutingLifts
