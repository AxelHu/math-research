import GaussianPins.OnePin.Interpolate

/-! Separation for every intermediate system and residual nullity at
the first stage. The contraction and the rotation are fixed. -/
noncomputable section
namespace OnePin.Family
open GaussianPins GaussianPins.Thin ExactPins Metric MeasureTheory Measure Set

variable (f : Family)

def cost (j : ℕ) : ℝ := if j=0 then 6*(f.p.m:ℝ) else denom*(6*(f.p.m:ℝ))

lemma cost_bound (j : ℕ) : f.cost j≤denom*(6*(f.p.m:ℝ)) := by
  unfold cost
  split
  · exact le_mul_of_one_le_left (by positivity) (by norm_num [denom])
  exact le_rfl

def sys (j : ℕ) : System f.p.size where
  b := f.p.b
  N := f.p.N
  digit := f.atDigit j
  C := f.cost j
  hN := f.p.large
  hb := f.p.base
  hC := by
    have := denom_pos
    unfold cost
    split <;> positivity
  bd := fun i => by
    unfold cost
    split
    · rename_i hj
      subst j
      exact (f.center_norm (j:=0) (i:=i) (by omega)).trans (by
        linarith [show 0≤(f.p.m:ℝ) by positivity])
    exact f.norm_bound _ _

lemma spaced (j : ℕ) : (f.sys j).Spaced (denom/4) := by
  have hd := denom_pos
  refine ⟨by positivity,fun i k h => ?_⟩
  have hc := div_le_div_of_nonneg_right (f.cost_bound j) (sub_pos.mpr f.p.large).le
  have hq := mul_le_mul_of_nonneg_left f.p.budget.le hd.le
  rw [←mul_div_assoc] at hq
  change denom/4+2*(f.cost j/(f.p.N-1)) ≤ dist (f.atDigit j i) (f.atDigit j k)
  exact le_trans (by linarith only [hc,hq,hd]) (f.gap j h)

lemma first_null {v : Circle} (hv : v∈common) :
    v∈zeroSet (f.sys 0).attractor := by
  have h := mem_iInter.mp hv f.p
  apply (f.sys 0).null_projection (f.sys 0).base_as_product f.p.lat (f.lattice_digit 0)
  · exact f.p.budget
  exact h

lemma final_net :
    (f.sys f.L).Net (denom*((f.p.m:ℝ)/2)) := by
  have hold := bright_net (h:=H) (le_refl H) f.p.wide
    (show H≤f.p.m by have := f.p.narrow; omega) f.p.base f.p.large
  have he (i : Fin f.L) :
      f.atDigit f.L (Fin.castAdd f.p.n i)=Thin.digit true f.p.m H i := by
    rw [f.bank_digit (j:=f.L) (i:=Fin.castAdd f.p.n i) ⟨i.isLt,i.isLt⟩,f.p.digit_bank]
    rfl
  intro v
  obtain ⟨i,hi⟩ := hold v
  refine ⟨Fin.castAdd f.p.n i,?_⟩
  intro t ht
  obtain ⟨j,hj⟩ := hi t ht
  refine ⟨Fin.castAdd f.p.n j,?_⟩
  change |t-(project v (f.atDigit f.L _) - project v (f.atDigit f.L _))|≤_
  rw [he,he]
  exact hj

end OnePin.Family
