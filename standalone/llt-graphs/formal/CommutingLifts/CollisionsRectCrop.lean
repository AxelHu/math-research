module
public import CommutingLifts.CollisionsRectWalk

/-!
# Zero padding and the interlacing conditions for a bounded row profile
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


def width (u : Shape b c) (i : ℕ) : ℕ :=
  if h : i < b then (u ⟨i,h⟩).val else 0

def crop (n : ℕ) (u : Shape b c) (i : Fin n) := width u i.val

def FitsIn (n : ℕ) (u : Shape b c) := ∀ i, n ≤ i → width u i = 0

def Valid (n : ℕ) (u : Shape b c) := Antitone u ∧ FitsIn n u

variable (u : Shape b c)

@[simp] theorem width_fin (i : Fin b) : width u i.val = (u i).val := by simp [width]

theorem width_bound (i : ℕ) : width u i ≤ c := by
  unfold width
  split
  · omega
  · exact Nat.zero_le _

theorem width_mono (h : Antitone u) : Antitone (width u) := by
  intro i j hij
  unfold width
  by_cases hj : j < b
  · rw [dite_eq_left hj,dite_eq_left (lt_of_le_of_lt hij hj)]
    exact h (show (⟨i,_⟩ : Fin b) ≤ ⟨j,_⟩ from hij)
  · rw [dite_eq_right hj]
    exact Nat.zero_le _

theorem crop_mono (h : Antitone u) : Antitone (crop n u) :=
  fun _ _ h' => width_mono u h h'

theorem fits_height {n : ℕ} (hn : b ≤ n) : FitsIn n u := by
  intro i hi
  exact dite_eq_right (not_lt.mpr (hn.trans hi))

theorem mass_crop (h : FitsIn n u) : mass (crop n u) = area u := by
  have he : area u = ∑ i ∈ range b, width u i := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [width_fin,area]
  rw [he,mass]
  refine (Fin.sum_univ_eq_sum_range (width u) n).trans ?_
  exact sum_congr_of_eq_on_inter
    (fun i _ hi => fits_height u le_rfl i (not_lt.mp (mt mem_range.mpr hi)))
    (fun i _ hi => h i (not_lt.mp (mt mem_range.mpr hi))) (fun _ _ _ => rfl)

variable {u} {v : Shape b c}

theorem determined (hu : FitsIn n u) (hv : FitsIn n v) (he : crop n u = crop n v) : u = v := by
  funext i
  apply Fin.ext
  rw [← width_fin,← width_fin]
  by_cases h : i.val < n
  · exact congrFun he ⟨i.val,h⟩
  · rw [hu _ (not_lt.mp h),hv _ (not_lt.mp h)]

theorem Step.row (h : Step u v) (k : ℕ) :
    width v (k+1) ≤ width u k ∧ width u k ≤ width v k := by
  by_cases hk : k < b
  · have h1 : width u k ≤ width v k := by
      simp only [width,dite_eq_left hk]
      exact h.1 _
    refine ⟨?_,h1⟩
    by_cases hj : k+1 < b
    · simp only [width,dite_eq_left hk,dite_eq_left hj]
      exact h.2 ⟨k,hk⟩ ⟨k+1,hj⟩ (Nat.lt_succ_self _)
    · rw [fits_height v le_rfl _ (not_lt.mp hj)]
      exact Nat.zero_le _
  have h' := Nat.le_of_not_lt hk
  simp only [fits_height u le_rfl _ h',fits_height v le_rfl _ h',
    fits_height v le_rfl _ (h'.trans (Nat.le_succ _)),le_refl,and_self]

theorem Step.valid (h : Step u v) (hu : FitsIn n u) : Valid (n+1) v := by
  refine ⟨h.upper,?_⟩
  rintro (_|i) hi
  · omega
  exact Nat.eq_zero_of_le_zero ((h.row i).1.trans_eq (hu i (by omega)))

theorem Step.between (h : Step u v) : crop n u ∈ interlaces (crop (n+1) v) :=
  (Rect.between _ _).mpr fun i => h.row i.val

end Rect

end Collisions

end
end CommutingLifts
