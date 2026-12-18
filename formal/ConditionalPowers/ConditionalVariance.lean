import ConditionalPowers.Characteristic

/-! Variance after replacing a terminal value by its conditional mean on
each finite descendant node. This verifies the paper's loss-of-residual
variance argument in any fixed unit direction. -/
noncomputable section
namespace ConditionalPowers.ConditionalVariance
open Finset Real
variable {I J : Type*} [Fintype I] [Fintype J]

theorem total_conditional_variance (w Z : I→J→ℝ) (m : I→ℝ) (a : ℝ)
    (hm : ∀ i,∑ j,w i j*(Z i j-m i)=0) :
    (∑ i,∑ j,w i j*(Z i j-a)^2) =
      (∑ i,(∑ j,w i j)*(m i-a)^2) + ∑ i,∑ j,w i j*(Z i j-m i)^2 := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∑ j, (w i j*(m i-a)^2+w i j*(Z i j-m i)^2 +
        (w i j*(Z i j-m i))*(2*(m i-a))) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
    _ = _ := by rw [sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,hm i,zero_mul,add_zero]

theorem conditional_mean_gain (w Z : I→J→ℝ) (m : I→ℝ) (a : ℝ)
    (hw : ∀ i j,0≤w i j) (hw1 : ∑ i,∑ j,w i j≤1)
    (hm : ∀ i,∑ j,w i j*(Z i j-m i)=0)
    {v R : ℝ} (hR' : ∀ i j,|Z i j-m i|≤R)
    (hv : v≤∑ i,∑ j,w i j*(Z i j-a)^2) :
    v-R^2≤∑ i,(∑ j,w i j)*(m i-a)^2 := by
  have H : (∑ i,∑ j,w i j*(Z i j-m i)^2)≤R^2 := by
    calc
      _ ≤ ∑ i,∑ j,w i j*R^2 := sum_le_sum fun i _=>sum_le_sum fun j _=>by
        apply mul_le_mul_of_nonneg_left _ (hw i j)
        rw [← sq_abs (Z i j-m i)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hR' i j) 2
      _ = (∑ i,∑ j,w i j)*R^2 := by simp_rw [← sum_mul]
      _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) hw1
  rw [total_conditional_variance w Z m a hm] at hv
  linarith

theorem spread_to_conditional_mean (w Z : I→J→ℝ) (m : I→ℝ) (a : ℝ)
    (hw : ∀ i j,0≤w i j) (hw1 : ∑ i,∑ j,w i j≤1)
    (hm : ∀ i,∑ j,w i j*(Z i j-m i)=0)
    {r R : ℝ} (hr : 0≤r) (hR' : ∀ i j,|Z i j-m i|≤R)
    (hSmall : 1/4≤∑ i,∑ j,if r≤|Z i j-a| then w i j else 0)
    (hrem : R^2≤r^2/8) :
    r^2/8≤∑ i,(∑ j,w i j)*(m i-a)^2 := by
  have hv := ConditionalPowers.spread_second
    (ι:=I×J) (fun p=>w p.1 p.2) (fun p=>Z p.1 p.2-a) (fun p=>hw p.1 p.2)
    r hr (by simpa only [Fintype.sum_prod_type] using hSmall)
  simp only [Fintype.sum_prod_type] at hv
  linarith [conditional_mean_gain w Z m a hw hw1 hm hR' hv]

end ConditionalPowers.ConditionalVariance
