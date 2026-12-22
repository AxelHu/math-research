import EntropySecondOrder.BlockCost

/-!
# One test family for a factor of a convolution

This interface is stable under approximations with converging entropy
and pointwise convergence of the three scalar score statistics.
-/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped Topology

namespace EntropySecondOrder
open EntropyIncrements EntropyIncrements.Gauss

structure Estimate (a : ℝ) (M η Q : ℝ → ℝ) : Prop where
  bounds : ∀ {s : ℝ}, 0 ≤ s → ∀ t,
    0 ≤ value M η Q s t ∧ value M η Q s t ≤ exp (2*s)*(1-M t)
  integrable : ∀ {s : ℝ}, 0 ≤ s → Integrable (value M η Q s)
  splice_bound : ∀ {s c : ℝ}, 0 ≤ s → 63 ≤ c →
    exp (2*s)*splice c (exp a) ≤ splice c (exp (∫ t, value M η Q s t))

namespace Block
open EntropyIncrements.Gauss.Correlated
variable {I : Type*} [Fintype I] [DecidableEq I] {Ω : I → Type*}
  [∀ i, Fintype (Ω i)] {w : ∀ i, Ω i → ℝ}
  (hw : ∀ i x, 0 < w i x) (hs : ∀ i, ∑ x, w i x = 1)
  (X : ∀ i, Ω i → ℝ) (A : Finset I)

include hw hs

theorem cost_bounds {s : ℝ} (h : 0 ≤ s) (t : ℝ) :
    0 ≤ cost w X A s t ∧
      cost w X A s t ≤ exp (2*s)*(1 - fisher (Gauss.weight w) (blockSum X univ) t) := by
  let D := productData hw hs X (fun _ : Unit => A) (fun _ => 1)
    (fun _ => zero_le_one) (fun _ => by simp; split <;> simp)
  have he : cost w X A s t = (1 - D.full.M t)^2 + D.η t + exp (2*s)*D.Q () t := rfl
  have hb := D.budget t
  simp only [Fintype.sum_unique, one_mul] at hb
  rw [he]
  change _ ∧ _ ≤ exp (2*s)*(1-D.full.M t)
  have hh := D.eta_nonneg t
  have hq := D.Q_nonneg () t
  constructor
  · exact add_nonneg (add_nonneg (sq_nonneg _) hh) (mul_nonneg (exp_pos _).le hq)
  · have he1 := one_le_exp_iff.mpr (show 0 ≤ 2*s by linarith)
    have haux := mul_le_mul_of_nonneg_right he1 (add_nonneg (sq_nonneg (1-D.full.M t)) hh)
    linarith only [haux, mul_le_mul_of_nonneg_left hb (exp_pos (2*s)).le]

end Block
end EntropySecondOrder
