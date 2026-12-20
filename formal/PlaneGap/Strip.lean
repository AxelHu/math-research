import PlaneGap.Thinning
import PlaneGap.Snapshot

/-! The exponential estimate survives origin averaging and any additional
finite randomization. The geometric input is an explicit bound on the
number of permitted child labels at each selected parent. -/

noncomputable section

namespace PlaneGap

open Finset Real MeasureTheory

namespace Law

variable {A R : Type*} [Fintype A] [Fintype R] (P : Law A) (Q : Law R)

theorem exp_avg (f : R → ℝ) : exp (Q.avg f) ≤ Q.avg (fun r => exp (f r)) := by
  simpa only [Law.avg,smul_eq_mul] using
    convexOn_exp.map_sum_le (fun r _ => Q.nonneg r) Q.total (fun r _ => Set.mem_univ (f r))

theorem exponential_mix (T : Finset A) (f : R → A → ℝ) (C : ℝ)
    (h : ∀ r, ∑ x ∈ T, P.p x * exp (f r x) ≤ C) :
    ∑ x ∈ T, P.p x * exp (Q.avg (fun r => f r x)) ≤ C := by
  have he := Q.avg_mono h
  rw [avg_const,avg_sum] at he
  apply le_trans _ he
  apply sum_le_sum
  intro x _
  rw [avg_mul]
  exact mul_le_mul_of_nonneg_left (Q.exp_avg _) (P.nonneg x)

end Law

namespace Shift

variable {I A B G : Type*} [DecidableEq I] [Fintype I] [Fintype A]
  [Fintype B] [DecidableEq B] [MeasurableSpace B] [MeasurableSingletonClass B]
  [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G]
  (μ : Measure G) [IsProbabilityMeasure μ]
  (c : I → A → G) (V : View G B)

theorem exponential_average (hv : ∀ j, Measurable (V.obs j))
    (P : Law (I → A)) (hp : ∀ x, 0 < P.p x)
    (s : ℕ → Bool) (C : ℕ → ℕ) (n : ℕ) (T : Finset (I → A))
    (hc : ∀ r j, j < n → s j = true → ∀ u, ((view c V r).children T j u).card ≤ C j) :
    (∑ x ∈ T, P.p x * exp (∫ r, term c V (mask s) P 0 n x r ∂μ)) ≤ budget s C n := by
  classical
  let k := record c V n
  have hk : Measurable k := measurable_record c V hv n
  letI := Measure.isProbabilityMeasure_map (μ := μ) hk.aemeasurable
  let Q := Law.discrete (μ.map k)
  let f := fun a x => term c V (mask s) P 0 n x (Function.invFun k a)
  have he (x : I → A) : (∫ r, term c V (mask s) P 0 n x r ∂μ) =
      Q.avg (fun a => f a x) :=
    (Law.average_record μ hk _ (same_term c V (mask s) P 0 n n le_rfl x)).symm
  simp_rw [he]
  apply P.exponential_mix Q T f
  intro a
  exact P.exponential_cost (view c V (Function.invFun k a)) hp s C n T (hc _)

end Shift

end PlaneGap
