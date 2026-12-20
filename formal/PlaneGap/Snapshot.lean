import PlaneGap.Periodic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! A finite record of all observations actually used by a family of windows.
The averaging parameter may have a continuous distribution. -/

noncomputable section

namespace PlaneGap

open Finset Real MeasureTheory

namespace Law

variable {K R : Type*} [MeasurableSpace K] [Fintype K] [MeasurableSingletonClass K]
  [MeasurableSpace R] [Nonempty R]

def discrete (ν : Measure K) [IsProbabilityMeasure ν] : Law K where
  p a := ν.real {a}
  nonneg _ := measureReal_nonneg
  total := by rw [sum_measureReal_singleton, coe_univ, probReal_univ]

theorem average_record (μ : Measure R) [IsProbabilityMeasure μ] {k : R → K}
    (hk : Measurable k) (f : R → ℝ) (hf : ∀ r s, k r = k s → f r = f s) :
    letI := Measure.isProbabilityMeasure_map (μ := μ) hk.aemeasurable
    (discrete (μ.map k)).avg (fun a => f (Function.invFun k a)) = ∫ r, f r ∂μ := by
  letI := Measure.isProbabilityMeasure_map (μ := μ) hk.aemeasurable
  let g := fun a => f (Function.invFun k a)
  have hg : Integrable g (μ.map k) := Integrable.of_finite
  have he : (fun r => g (k r)) = f := by
    funext r
    exact hf _ _ (Function.invFun_eq ⟨r,rfl⟩)
  have h := integral_map hk.aemeasurable hg.aestronglyMeasurable
  rw [he, integral_fintype hg] at h
  simpa only [avg,discrete,smul_eq_mul] using h

end Law

namespace Shift

variable {I A B G : Type*} [DecidableEq I] [Fintype I] [AddCommGroup G]
  (c : I → A → G) (V : View G B)

def record (n : ℕ) (r : G) (j : Fin (n+1)) (x : I → A) :=
  (view c V r).obs j.val x

omit [DecidableEq I] in
theorem measurable_record [MeasurableSpace G] [MeasurableAdd G] [MeasurableSpace B]
    (hv : ∀ j, Measurable (V.obs j)) (n : ℕ) : Measurable (record c V n) := by
  refine measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun x => ?_
  exact (hv j.val).comp (measurable_const_add (position c x))

variable [Fintype A] [DecidableEq B]

theorem same_term (w : ℕ → ℝ) (P : Law (I → A)) (l t n : ℕ) (ht : t ≤ n)
    (x : I → A) (r s : G) (hrs : record c V n r = record c V n s) :
    term c V w P l t x r = term c V w P l t x s := by
  have same (j : ℕ) (hj : j ≤ n) :
      P.info (view c V r) j x = P.info (view c V s) j x := by
    have he : (view c V r).obs j = (view c V s).obs j :=
      congrFun hrs ⟨j,Nat.lt_succ_of_le hj⟩
    simp only [Law.info, Law.cell, he]
  unfold term portion
  apply sum_congr rfl
  intro j hj
  have h := (mem_Ico.mp hj).2
  rw [same (j+1) (by omega),same j (by omega)]

end Shift

end PlaneGap
