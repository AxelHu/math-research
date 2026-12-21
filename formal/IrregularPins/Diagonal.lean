import IrregularPins.Surface

/-! The symmetric surface lies strictly between consecutive half-integers. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles PairedEntropy Real
open scoped Classical

namespace IrregularPins


def diagonal (d : ℝ) := d*(d+1)/(2*d+1)

theorem diagonal_bounds {d : ℝ} (hd : 3 ≤ d) :
    d < 2*diagonal d ∧ 2*diagonal d < d+1 ∧ diagonal d < d-1 := by
  have h : 0 < 2*d+1 := by linarith
  unfold diagonal
  rw [← mul_div_assoc,lt_div_iff₀ h,div_lt_iff₀ h,div_lt_iff₀ h]
  have hp := mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ d+1 by linarith)
  exact ⟨by linarith,by linarith,by linarith⟩

theorem diagonal_surface {d : ℝ} (hd : 3 ≤ d) :
    Surface d (diagonal d) (diagonal d) (diagonal d) := by
  obtain ⟨h₁,_,ht⟩ := diagonal_bounds hd
  refine ⟨hd,by linarith,le_rfl,le_rfl,ht,?_⟩
  have h : 0 < 2*d+1 := by linarith
  have h' : 0 < d+1 := by linarith
  unfold diagonal
  field_simp
  ring

theorem diagonal_noninteger {D : ℕ} (hd : 3 ≤ D) : (⌊diagonal D⌋₊:ℝ) < diagonal D := by
  have hh : 3 ≤ (D:ℝ) := by exact_mod_cast hd
  obtain ⟨h₁,h₂,_⟩ := diagonal_bounds hh
  have he := Nat.floor_le (diagonal_surface hh).pos.le
  refine he.lt_of_ne ?_
  intro h
  rw [← h] at h₁ h₂
  have hx : D < 2 * ⌊diagonal D⌋₊ := by exact_mod_cast h₁
  have hy : 2 * ⌊diagonal D⌋₊ < D+1 := by exact_mod_cast h₂
  omega

theorem integer_stops {d q ζ β : ℝ} (hd : 1 ≤ d) (hq : 0 ≤ q) (hb : 0 ≤ β)
    {n : ℕ} (hn : 0 < n) :
    Stops (bits n) (bits (n/2)) (bits (3*n/4)) q (weight (d-1))
      (zoomFraction d ζ) β (log 2) := by
  have hp := sub_nonneg.mpr hd
  have hh : 0 ≤ log 2 := log_nonneg (by norm_num)
  refine ⟨bits_pos hn,hh,hq,weight_pos hp,(weight_lt hp).le,hb,?_,?_⟩
  · have e : (n:ℝ) ≤ 2*(↑(n/2:ℕ):ℝ)+1 := by
      exact_mod_cast (show n ≤ 2*(n/2)+1 by omega)
    unfold bits
    linarith only [mul_le_mul_of_nonneg_right e hh,hh]
  · have e : 3*(n:ℝ) ≤ 4*(↑(3*n/4:ℕ):ℝ)+3 := by
      exact_mod_cast (show 3*n ≤ 4*(3*n/4)+3 by omega)
    unfold bits
    linarith only [mul_le_mul_of_nonneg_right e hh,hh]

theorem half_clock (n : ℕ) : bits (n/2) ≤ bits n/2 := by
  have e : 2*(↑(n/2:ℕ):ℝ) ≤ n := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
  unfold bits
  linarith only [mul_le_mul_of_nonneg_right e (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

end IrregularPins
