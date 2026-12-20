import SparseReturns.Witness

/-!
# Orbit growth in one square

At every step the orbit gains at least one point until the full orbit
is attained. No separate upper bound for either generator order is used.
-/

open Finset

namespace SparseReturns
noncomputable section

def iterate (y : ℝ) (i j : ℕ) := Int.fract ((2:ℝ)^i*3^j*y)

def orbit (y : ℝ) (M : ℕ) : Finset ℝ :=
  Finset.univ.image (value y : Square M → ℝ)

variable {y z : ℝ} {M N : ℕ}

theorem orbit_mem :
    z ∈ orbit y M ↔ ∃ i < M, ∃ j < M, iterate y i j = z := by
  simp only [orbit, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨⟨i,hi⟩,⟨j,hj⟩⟩,rfl⟩
    exact ⟨i,hi,j,hj,by simp [iterate, value, scale]⟩
  · rintro ⟨i,hi,j,hj,rfl⟩
    exact ⟨(⟨i,hi⟩,⟨j,hj⟩),by simp [iterate, value, scale]⟩

theorem orbit_mono (y : ℝ) (h : M ≤ N) : orbit y M ⊆ orbit y N := by
  intro z hz
  obtain ⟨i,hi,j,hj,rfl⟩ := orbit_mem.mp hz
  exact orbit_mem.mpr ⟨i,lt_of_lt_of_le hi h,j,lt_of_lt_of_le hj h,rfl⟩

theorem fract_times (k : ℕ) (x : ℝ) :
    Int.fract (k*Int.fract x) = Int.fract (k*x) := by
  apply Int.fract_eq_fract.mpr
  refine ⟨-((k:ℤ)*⌊x⌋), ?_⟩
  unfold Int.fract
  push_cast
  ring

theorem iterate_two (y : ℝ) (i j : ℕ) :
    Int.fract (2*iterate y i j) = iterate y (i+1) j := by
  unfold iterate
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, fract_times]
  congr 1
  ring

theorem iterate_three (y : ℝ) (i j : ℕ) :
    Int.fract (3*iterate y i j) = iterate y i (j+1) := by
  unfold iterate
  rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, fract_times]
  congr 1
  ring

theorem orbit_closed (he : orbit y (M+1) ⊆ orbit y M) (hz : z ∈ orbit y M) :
    Int.fract (2*z) ∈ orbit y M ∧ Int.fract (3*z) ∈ orbit y M := by
  obtain ⟨i,hi,j,hj,rfl⟩ := orbit_mem.mp hz
  rw [iterate_two,iterate_three]
  exact ⟨he (orbit_mem.mpr ⟨i+1,by omega,j,by omega,rfl⟩),
    he (orbit_mem.mpr ⟨i,by omega,j+1,by omega,rfl⟩)⟩

theorem orbit_stable (he : orbit y (M+1) ⊆ orbit y M) (N : ℕ) :
    orbit y N ⊆ orbit y M := by
  intro z hz
  obtain ⟨i,hi,j,hj,rfl⟩ := orbit_mem.mp hz
  clear hi hj hz
  induction j with
  | zero =>
    induction i with
    | zero => exact he (orbit_mem.mpr ⟨0,by omega,0,by omega,rfl⟩)
    | succ i ih => rw [← iterate_two]; exact (orbit_closed he ih).1
  | succ j ih => rw [← iterate_three]; exact (orbit_closed he ih).2

theorem orbit_growth (y : ℝ) (M N : ℕ) :
    min M (orbit y N).card ≤ (orbit y M).card := by
  induction M with
  | zero => simp
  | succ M ih =>
    by_cases h : (orbit y (M+1)).card ≤ (orbit y M).card
    · have he := Finset.eq_of_subset_of_card_le (orbit_mono y (Nat.le_succ M)) h
      have hs := Finset.card_le_card (orbit_stable (le_of_eq he.symm) N)
      rw [← he]
      exact (min_le_right _ _).trans hs
    · omega

end
end SparseReturns
