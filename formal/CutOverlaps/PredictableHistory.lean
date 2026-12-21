import CutOverlaps.PredictableBounds

noncomputable section

/-! A filtration is specified by a finite measurable
partition at each time. It suffices that the past bill
and the current decision be visible on this partition. -/

open MeasureTheory Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Predict

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (F : ℕ → I → Ω → ℝ) (G : ℕ → Set Ω)

def paid (k : ℕ) (x : Ω) := if x ∈ G k then ∑ i, F k i x else 0

def carry (n : ℕ) (x : Ω) := ∑ k ∈ range n, paid F G k x

omit [MeasurableSpace Ω] in
theorem next (k : ℕ) (x : Ω) :
    carry F G (k+1) x = carry F G k x + paid F G k x := by
  rw [carry,carry,sum_range_succ]

structure Rows (Q : Measure Ω) (D η : ℝ) (n : ℕ) where
  past : ℕ → Cells Ω
  range : ∀ k < n, ∀ i x, 0 ≤ F k i x ∧ F k i x ≤ D
  fixed : ∀ k < n, ∀ x, ∀ y ∈ (past k).atPoint x, y ∈ G k ↔ x ∈ G k
  visible : ∀ k < n, ∀ x, ∀ y ∈ (past k).atPoint x, carry F G k y = carry F G k x
  split : ∀ k < n, ∀ x ∈ G k, free Q ((past k).atPoint x) (F k)
  low : ∀ k < n, ∀ x ∈ G k, ∑ i, mean Q ((past k).atPoint x) (F k i) ≤ η

end CutOverlaps.Dictionary.Predict

/-! On discarded rows the exponential charge is one.
The event gate is chosen before seeing the increments. -/

open MeasureTheory Real Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Predict.Rows

variable {Ω I : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
    [Fintype I] {F : ℕ → I → Ω → ℝ} {G : ℕ → Set Ω}
    {Q : Measure Ω} [IsFiniteMeasure Q] {D η : ℝ} {n : ℕ}
    (r : Rows F G Q D η n)

theorem decision (hd : 0 < D) (hn : 0 ≤ η) {k : ℕ} (hk : k < n)
    (C : Set Ω) (part : C ∈ (r.past k).parts) :
    (∫ y in C, exp (paid F G k y/D) ∂Q) ≤ Q.real C * exp (slope/D*η) := by
  obtain ⟨x,rfl⟩ := (r.past k).represented part
  let U := (r.past k).atPoint x
  by_cases h : x ∈ G k
  · refine le_trans (le_of_eq (setIntegral_congr_fun ((r.past k).meas x) ?_))
      (row Q U (F k) univ hd (fun i y _ => r.range k hk i y) (r.split k hk x h)
        (r.low k hk x h))
    intro y hy
    simp only [paid,if_pos ((r.fixed k hk x y hy).mpr h)]
  have eq : Set.EqOn (fun y => exp (paid F G k y/D)) (fun _ => 1) U := by
    intro y hy
    simp only [paid,if_neg (mt (r.fixed k hk x y hy).mp h),zero_div,exp_zero]
  rw [setIntegral_congr_fun ((r.past k).meas x) eq,setIntegral_const,smul_eq_mul,mul_one]
  exact le_mul_of_one_le_right measureReal_nonneg
    (one_le_exp_iff.mpr (mul_nonneg (div_nonneg slope_nn hd.le) hn))

end CutOverlaps.Dictionary.Predict.Rows

/-! The whole past bill factors out of the current
conditional exponential moment. -/

open MeasureTheory Real Finset
namespace CutOverlaps.Dictionary.Predict.Rows

variable {Ω I : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
    [Fintype I] {F : ℕ → I → Ω → ℝ} {G : ℕ → Set Ω}
    {Q : Measure Ω} [IsFiniteMeasure Q] {D η : ℝ} {n : ℕ}
    (r : Rows F G Q D η n)

theorem history (hd : 0 < D) (hn : 0 ≤ η) {k : ℕ} (hk : k < n)
    (C : Set Ω) (part : C ∈ (r.past k).parts) :
    (∫ y in C, exp (carry F G (k+1) y/D) ∂Q) ≤
      (∫ y in C, exp (carry F G k y/D) ∂Q) * exp (slope/D*η) := by
  have bound := r.decision hd hn hk C part
  obtain ⟨x,hx⟩ := (r.past k).represented part
  let z := exp (carry F G k x/D)
  have old : Set.EqOn (fun y => exp (carry F G k y/D)) (fun _ => z) C := by
    intro y hy
    change exp (carry F G k y/D) = exp (carry F G k x/D)
    rw [r.visible k hk x y (hx.symm ▸ hy)]
  have eq : Set.EqOn (fun y => exp (carry F G (k+1) y/D))
      (fun y => z*exp (paid F G k y/D)) C := by
    intro y hy
    change exp (carry F G (k+1) y/D) = exp (carry F G k x/D)*exp (paid F G k y/D)
    rw [next,add_div,exp_add,r.visible k hk x y (hx.symm ▸ hy)]
  have hC := (r.past k).part_meas part
  rw [setIntegral_congr_fun hC eq,integral_const_mul,setIntegral_congr_fun hC old,
    setIntegral_const,smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left bound (exp_pos _).le).trans_eq (by unfold z; ring)

end CutOverlaps.Dictionary.Predict.Rows
