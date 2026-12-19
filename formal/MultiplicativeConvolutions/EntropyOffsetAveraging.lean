import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Order.Floor.Semiring

/-! Corrected block iteration with all initial offsets, producing a
continuous-time Markov average without assuming Feller continuity. -/
noncomputable section
namespace MultiplicativeConvolutions.EntropyOffsetAveraging

open Filter Set MeasureTheory
open scoped BigOperators

theorem iterate_block_lower (A E : ℝ→ℝ) {j : ℝ} (hj : 0<j)
    (hA : ∀ r≥0,0≤A r) (hStep : ∀ r≥0,A r+E r≤A (r+j))
    (r : ℝ) (hr : 0≤r) (n : ℕ) :
    (∑ k∈Finset.range n,E (r+(k:ℝ)*j))≤A (r+(n:ℝ)*j) := by
  induction n with
  | zero => simpa using hA r hr
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h := hStep (r+(n:ℝ)*j) (by positivity)
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc]
    exact (add_le_add ih le_rfl).trans h

theorem time_offset_sum_integral (E : ℝ→ℝ) (hI : ∀ a b,IntervalIntegrable E volume a b)
    (j : ℝ) (n : ℕ) :
    (∫ r in 0..j,∑ k∈Finset.range n,E (r+(k:ℝ)*j))=∫ r in 0..(n:ℝ)*j,E r := by
  have hK (k : ℕ) : IntervalIntegrable (fun r=>E (r+(k:ℝ)*j)) volume 0 j :=
    (IntervalIntegrable.comp_add_right_iff (by finiteness)).2
      (by simpa only [zero_add] using hI ((k:ℝ)*j) (j+(k:ℝ)*j))
  rw [intervalIntegral.integral_finset_sum (fun k _=>hK k)]
  calc
    _ = ∑ k∈Finset.range n,∫ r in (k:ℝ)*j..((k+1:ℕ):ℝ)*j,E r := by
      apply Finset.sum_congr rfl
      intro k _
      rw [intervalIntegral.integral_comp_add_right,zero_add,Nat.cast_succ,add_mul,one_mul,add_comm j]
    _ = _ := by
      simpa only [Nat.cast_zero,zero_mul] using
        (intervalIntegral.sum_integral_adjacent_intervals (a:=fun k=>(k:ℝ)*j) (n:=n) (fun k _=>hI _ _))

theorem averaged_offsets_lower (A E : ℝ→ℝ) {j : ℝ} (hj : 0<j) (M : ℝ)
    (hA : ∀ r≥0,0≤A r)
    (hStep : ∀ r≥0,A r+E r≤A (r+j))
    (hLength : ∀ (r b : ℝ), 0 ≤ r → r ≤ b → A r - M ≤ A b)
    (hI : ∀ a b,IntervalIntegrable E volume a b) (b : ℝ) (n : ℕ)
    (hb : ((n+1:ℕ):ℝ)*j≤b) :
    (∫ r in 0..(n:ℝ)*j,E r)/j-M≤A b := by
  have hK (k : ℕ) : IntervalIntegrable (fun r=>E (r+(k:ℝ)*j)) volume 0 j :=
    (IntervalIntegrable.comp_add_right_iff (by finiteness)).2
      (by simpa only [zero_add] using hI ((k:ℝ)*j) (j+(k:ℝ)*j))
  have hInt : IntervalIntegrable (fun r=>∑ k∈Finset.range n,E (r+(k:ℝ)*j)) volume 0 j := by
    have he : (fun r=>∑ k∈Finset.range n,E (r+(k:ℝ)*j))=
         ∑ k∈Finset.range n,(fun r=>E (r+(k:ℝ)*j)) := by
      funext r
      rw [Finset.sum_apply]
    rw [he]
    exact IntervalIntegrable.sum (Finset.range n) (fun k _=>hK k)
  have h := intervalIntegral.integral_mono_on hj.le hInt (intervalIntegrable_const (c:=A b+M)) (fun r hr=>by
    have h₁ := iterate_block_lower A E hj hA hStep r hr.1 n
    have h₂ := hLength (r+(n:ℝ)*j) b (add_nonneg hr.1 (by positivity)) (by
      have : (n:ℝ)*j+j≤b := by simpa only [Nat.cast_succ,add_mul,one_mul] using hb
      linarith only [this,hr.2])
    linarith only [h₁,h₂])
  rw [time_offset_sum_integral E hI,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h
  have H : (∫ r in 0..(n:ℝ)*j,E r)/j≤A b+M :=
    (div_le_iff₀ hj).mpr (by simpa [mul_comm] using h)
  linarith only [H]

theorem real_time_uniform_linear_lower (A E : ℝ→ℝ) {j : ℝ} (hj : 0<j) (M u R : ℝ)
    (hu : 0≤u) (hA : ∀ r≥0,0≤A r)
    (hStep : ∀ r≥0,A r+E r≤A (r+j))
    (hLength : ∀ (r b : ℝ), 0 ≤ r → r ≤ b → A r - M ≤ A b)
    (hI : ∀ a b,IntervalIntegrable E volume a b)
    (hMean : ∀ T≥R,(∫ r in 0..T,E r)≥T*(j*u)) :
    ∀ b≥0,u*b-(u*(max R 0+2*j)+max M 0)≤A b := by
  intro b hb
  by_cases hR : max R 0+2*j≤b
  · let n := ⌊b/j⌋₊-1
    have hOne : 1≤⌊b/j⌋₊ := (Nat.le_floor_iff (div_nonneg hb hj.le)).mpr (by
      rw [Nat.cast_one,le_div_iff₀ hj]
      linarith [le_max_right R 0])
    have hn : n+1=⌊b/j⌋₊ := Nat.sub_add_cancel hOne
    have hUpper : ((n+1:ℕ):ℝ)*j≤b := by
      rw [hn,←le_div_iff₀ hj]
      exact Nat.floor_le (div_nonneg hb hj.le)
    have hLower : b<(n:ℝ)*j+2*j := by
      have h := (div_lt_iff₀ hj).mp (Nat.lt_floor_add_one (b/j))
      rw [←hn,Nat.cast_succ] at h
      linarith only [h]
    have hRT : R≤(n:ℝ)*j := by linarith only [hR,hLower,le_max_left R 0]
    have h := averaged_offsets_lower A E hj M hA hStep hLength hI b n hUpper
    have h' := (le_div_iff₀ hj).mpr (show (n:ℝ)*j*u*j≤(∫ r in 0..(n:ℝ)*j,E r) from
      (le_of_eq (by ring)).trans (hMean _ hRT))
    have hb' : u*b≤u*((n:ℝ)*j+2*j) := mul_le_mul_of_nonneg_left hLower.le hu
    have hM : M≤max M 0 := le_max_left _ _
    have hN : 0≤u*max R 0 := mul_nonneg hu (le_max_right _ _)
    nlinarith only [h,h',hb',hM,hN]
  · have h := mul_le_mul_of_nonneg_left (le_of_not_ge hR) hu
    have h₀ := hA b hb
    linarith only [h,h₀,le_max_right M 0]

end MultiplicativeConvolutions.EntropyOffsetAveraging
