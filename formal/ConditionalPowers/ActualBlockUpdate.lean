import ConditionalPowers.ActualBlockSpread
import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic
noncomputable section
open Finset Set Real MeasureTheory
open scoped Classical RealInnerProductSpace
namespace ConditionalPowers.ActualBlockUpdate
open ActualBlockCenters ConditionalCenters
variable {X I U V:Type*} [MeasurableSpace X] [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U] in
theorem terminal_witness (μ:Measure X) (C:Set X) (hm:MeasurableSet C) (T:X→U) (u:U)
    (hh:(ProbabilityTheory.cond μ C).real (T ⁻¹' {u})≠0) : ∃ x∈C,T x=u := by
  by_contra! h
  have he:C∩T ⁻¹' {u}=∅:=Set.eq_empty_iff_forall_notMem.mpr (fun x hx=>h x hx.1 hx.2)
  apply hh;simp [measureReal_def,ProbabilityTheory.cond_apply hm,he]

theorem col_eq (μ:Measure X) [IsFiniteMeasure μ] (G:X→I) (hG:Measurable G) (T:X→U) (hT:Measurable T) (u:U) :
     ∑ i,mass μ G T i u=μ.real (T ⁻¹' {u}) := by
  simpa only [Finset.sum_ite_eq',Finset.mem_univ,if_true] using event μ G hG T hT (fun _ v=>v=u)

def total (μ:Measure X) (T:X→U) (Z:U→V):V:=∑ u,μ.real (T ⁻¹' {u}) • Z u

theorem update (μ:Measure X) [IsProbabilityMeasure μ] (G:X→I) (hG:Measurable G) (T:X→U) (hT:Measurable T)
     (Z:U→V) : ∑ i,row μ G T i • mean μ G T Z i=total μ T Z := by
  have H i:row μ G T i • mean μ G T Z i=∑ u,mass μ G T i u • Z u:=by
    simp only [mean,Finset.smul_sum,smul_smul]
    apply sum_congr rfl;intro u _
    suffices row μ G T i*(mass μ G T i u/row μ G T i)=mass μ G T i u by rw [this]
    by_cases he:row μ G T i=0
    · have hz:mass μ G T i u=0:=le_antisymm ((single_le_sum (s:=univ) (f:=mass μ G T i)
        (fun _ _=>measureReal_nonneg) (mem_univ u)).trans he.le) measureReal_nonneg
      simp [hz]
    · field_simp
  simp_rw [H];rw [sum_comm];simp only [←sum_smul,col_eq μ G hG T hT,total]

/-- On zero-probability descendants set the increment to zero; no
impossible word needs to satisfy a geometric bound. The center and the
law of every positive descendant are unchanged. -/
def inc (μ:Measure X) (G:X→I) (T:X→U) (Z:U→V) (s:ℝ) (i:I):V:=
  if row μ G T i=0 then 0 else s • (mean μ G T Z i-total μ T Z)

theorem increments (μ:Measure X) [IsProbabilityMeasure μ] (G:X→I) (hG:Measurable G) (T:X→U) (hT:Measurable T)
    (Z:U→V) (s:ℝ) (hs:0≤s) (c:V) (D:ℝ) (hD:0≤D)
    (hr:∀ u,μ.real (T ⁻¹' {u})≠0 → ‖Z u-c‖≤D) :
    (∀ i,‖inc μ G T Z s i‖≤2*s*D) ∧ ∀ ξ:V,∑ i,row μ G T i*⟪ξ,inc μ G T Z s i⟫=0 := by
  classical
  have hpos i:0≤row μ G T i:=sum_nonneg (fun _ _=>measureReal_nonneg)
  have row1:=sum_row μ G hG T hT
  have H:=update μ G hG T hT Z
  have hm i (hi:row μ G T i≠0):‖mean μ G T Z i-c‖≤D:=by
    apply barycenter_ball (fun u=>mass μ G T i u/row μ G T i) Z (fun u=>div_nonneg measureReal_nonneg (hpos i)) (by rw [←sum_div];exact div_self hi)
    intro u hu
    have h0:mass μ G T i u≠0:=by intro e;simp [e] at hu
    apply hr u;rw [←col_eq μ G hG T hT u]
    exact ne_of_gt ((lt_of_le_of_ne measureReal_nonneg h0.symm).trans_le (single_le_sum (s:=univ) (f:=fun i=>mass μ G T i u) (fun _ _=>measureReal_nonneg) (mem_univ i)))
  have hc:‖total μ T Z-c‖≤D:=H ▸ barycenter_ball (row μ G T) (mean μ G T Z) hpos row1 c D hm
  refine ⟨?_,?_⟩
  · intro i;by_cases hi:row μ G T i=0
    · simp [inc,hi];positivity
    rw [inc,if_neg hi,norm_smul_of_nonneg hs]
    have h:=dist_triangle (mean μ G T Z i) c (total μ T Z)
    simp only [dist_eq_norm] at h;rw [norm_sub_rev c (total μ T Z)] at h
    exact (mul_le_mul_of_nonneg_left (h.trans (by linarith only [hm i hi,hc]: _≤2*D)) hs).trans_eq (by ring)
  · intro ξ
    have hh (i:I):row μ G T i*⟪ξ,inc μ G T Z s i⟫=s*(row μ G T i*(⟪ξ,mean μ G T Z i⟫-⟪ξ,total μ T Z⟫)) := by
      by_cases hi:row μ G T i=0
      · simp [hi]
      · simp [inc,hi,real_inner_smul_right,inner_sub_right];ring
    simp_rw [hh];rw [←mul_sum,←H]
    rw [projected_child_mean_centered (row μ G T) (mean μ G T Z) row1 ξ,mul_zero]
#print axioms increments
#print axioms update
end ConditionalPowers.ActualBlockUpdate
