import ConditionalPowers.ConditionalVariance
import ConditionalPowers.ConditionalCenters
import Mathlib.Tactic
noncomputable section
open Finset Real
open scoped RealInnerProductSpace
namespace ConditionalPowers.SupportedBlockVariance
open ConditionalVariance
variable {I U V:Type*} [Fintype I] [Fintype U] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Complete-row version of the variance comparison. The actual
stopped partition has many incompatible (child, terminal) pairs with
zero mass. Their endpoint values need satisfy no diameter estimate. -/
theorem supported (p:I→U→ℝ) (x:U→ℝ) (m:I→ℝ) (a:ℝ) (hp:∀ i u,0≤p i u)
    (h1:(∑ i,∑ u,p i u)=1) (hm:∀ i,∑ u,p i u*(x u-m i)=0)
    (r R:ℝ) (hr:0≤r) (hsmall:(∑ i,∑ u,if |x u-a|≤r then p i u else 0)≤3/4)
    (hdiam:∀ i u,p i u≠0 → |x u-m i|≤R) (hrem:R^2≤r^2/8) :
    r^2/8≤∑ i,(∑ u,p i u)*(m i-a)^2 := by
  classical
  have mass:(∑ i,∑ u,if |x u-a|≤r then p i u else 0)+(∑ i,∑ u,if r < |x u-a| then p i u else 0)=1 := by
    rw [←h1,←sum_add_distrib]
    apply sum_congr rfl;intro i _;rw [←sum_add_distrib]
    apply sum_congr rfl;intro u _;by_cases H:|x u-a|≤r
    · simp [H,not_lt_of_ge H]
    · simp [H,lt_of_not_ge H]
  have spread:(1/4:ℝ)≤∑ i,∑ u,if r≤|x u-a| then p i u else 0 := by
    apply le_trans (b:=(∑ i,∑ u,if r < |x u-a| then p i u else 0)) (by linarith) _
    apply sum_le_sum;intro i _;apply sum_le_sum;intro u _
    by_cases h:r < |x u-a|
    · simp [h,h.le]
    · by_cases he:r≤|x u-a| <;> simp [h,he,hp]
  have hv:=ConditionalPowers.spread_second (ι:=I×U) (fun t=>p t.1 t.2) (fun t=>x t.2-a)
    (fun t=>hp t.1 t.2) r hr (by simpa only [Fintype.sum_prod_type] using spread)
  simp only [Fintype.sum_prod_type] at hv
  have loss:(∑ i,∑ u,p i u*(x u-m i)^2)≤R^2 := by
    calc
      _ ≤ ∑ i,∑ u,p i u*R^2:=sum_le_sum (fun i _=>sum_le_sum (fun u _=>by
        by_cases hz:p i u=0
        · simp [hz]
        rw [←sq_abs (x u-m i)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hdiam i u hz) 2) (hp i u)))
      _ = _:=by simp_rw [←sum_mul];rw [h1,one_mul]
  have e:=total_conditional_variance p (fun _ u=>x u) m a hm
  linarith
#print axioms supported
end ConditionalPowers.SupportedBlockVariance
