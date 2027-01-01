import PNShared

/-! # Digit probability vectors with a common pair of positive coordinates -/

noncomputable section
open Finset
open scoped Classical

namespace Normality

def charDigit (b : ℕ) (w : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ j ∈ range b, (w j:ℂ) * wave (j*t)

structure Law (b : ℕ) (a : ℝ) where
  weight : ℕ → ℝ
  nn : ∀ j < b, 0 ≤ weight j
  mass : ∑ j ∈ range b, weight j = 1
  zero : a ≤ weight 0
  one : a ≤ weight 1

theorem pair_bound {b : ℕ} (hb : 1 < b) {a : ℝ}
    (ha : 0 < a) (w : Law b a) (t : ℝ) :
    ‖charDigit b w.weight t‖ ≤ major a t := by
  let v (j : ℕ) : ℝ := w.weight j - (if j = 0 then a else 0) - (if j = 1 then a else 0)
  have hv (j : ℕ) (hj : j ∈ range b) : 0 ≤ v j := by
    by_cases hz : j = 0
    · simpa [v,hz] using w.zero
    by_cases ho : j = 1
    · simpa [v,ho] using w.one
    simpa [v,hz,ho] using w.nn j (mem_range.mp hj)
  have h0 : 0 < b := Nat.zero_lt_of_lt hb
  have mass : ∑ j ∈ range b, v j = 1-2*a := by
    simp only [v,sum_sub_distrib,w.mass]
    simp [hb,h0]
    ring
  have dist : ‖charDigit b v t‖ ≤ 1-2*a := by
    refine (norm_sum_le _ _).trans ?_
    rw [← mass]
    apply le_of_eq
    refine sum_congr rfl (fun i hi => ?_)
    rw [norm_mul, wave_unit,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (hv i hi)]
  have main : charDigit b w.weight t = charDigit b v t + (a:ℂ)*(1 + wave t) := by
    have pin (j : ℕ) : (w.weight j:ℂ) * wave (j*t) =
        (v j:ℂ)*wave (j*t) + (if j=0 then (a:ℂ) else 0) +
        (if j=1 then (a:ℂ)*wave t else 0) := by
      have zero : wave 0 = 1 := by simpa using wave_int 0
      unfold v
      by_cases h : j = 0
      · simp [h,zero]
      by_cases h' : j = 1
      · simp [h',sub_mul]
      simp [h,h']
    unfold charDigit
    simp_rw [pin]
    rw [sum_add_distrib,sum_add_distrib]
    simp [h0,hb]
    ring
  rw [main]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  exact add_le_add_left dist _

end Normality
