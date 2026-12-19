import ConditionalPowers.ActualBlockCenters
import Mathlib.Tactic
noncomputable section
open Set Finset MeasureTheory Real
open scoped Classical RealInnerProductSpace
namespace ConditionalPowers.ActualBlockSpread
open ActualBlockCenters ConditionalCenters
variable {X U I V:Type*} [MeasurableSpace X] [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U]
  [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [Fintype I] [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U] [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem witness (μ:Measure X) (G:X→I) (T:X→U) (i:I) (u:U) (h:mass μ G T i u≠0) :
    ∃ x,G x=i ∧ T x=u := by
  have hn:(((fun x=>(G x,T x)) ⁻¹' {(i,u)}):Set X).Nonempty:=by
    by_contra! he;apply h;simp only [mass,he,measureReal_empty]
  obtain ⟨x,hx⟩:=hn
  exact ⟨x,congrArg Prod.fst hx,congrArg Prod.snd hx⟩

omit [Fintype I] [MeasurableSpace U] [MeasurableSingletonClass U] [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem within (μ:Measure X) (G:X→I) (T:X→U) (Z:U→V) (c:I→V) (D:ℝ)
    (hD:∀ x,‖Z (T x)-c (G x)‖≤D) (i:I) (hi:row μ G T i≠0) :
    ‖mean μ G T Z i-c i‖≤D := by
  have hp u:0≤mass μ G T i u:=measureReal_nonneg
  have hR:0≤row μ G T i:=sum_nonneg (fun u _=>hp u)
  apply barycenter_ball (fun u=>mass μ G T i u/row μ G T i) Z (fun u=>div_nonneg (hp u) hR) (by rw [←sum_div];exact div_self hi)
  intro u hu
  obtain ⟨x,hg,ht⟩:=witness μ G T i u (by intro hz;simp [hz] at hu)
  simpa only [hg,ht] using hD x

/-- Quantitative conditional-mean covariance in any nondeficient
unit direction under the *actual* law on addresses in the parent and
the terminal cell. The conditional mean uses the true descendant
row, not an arbitrarily supplied stochastic kernel. -/
theorem spread (μ:Measure X) [IsProbabilityMeasure μ] (G:X→I) (hG:Measurable G) (T:X→U) (hT:Measurable T)
    (Z:U→V) (c:I→V) (ξ:V) (hξ:‖ξ‖=1) (s r D t:ℝ) (hs:0≤s) (hr:0≤r)
    (hD:∀ x,‖Z (T x)-c (G x)‖≤D)
    (hsmall:μ.real {x| |s*⟪ξ,Z (T x)⟫-t|≤r}≤3/4) (hrem:(2*s*D)^2≤r^2/8) :
    r^2/8≤∑ i,μ.real (G ⁻¹' {i})*(s*⟪ξ,mean μ G T Z i⟫-t)^2 := by
  have hq:=SupportedBlockVariance.supported (mass μ G T) (fun u=>s*⟪ξ,Z u⟫) (fun i=>s*⟪ξ,mean μ G T Z i⟫) t
    (fun _ _=>measureReal_nonneg) (sum_row μ G hG T hT) (fun i=>centered μ G T Z i ξ s) r (2*s*D) hr
    ((event μ G hG T hT (fun _ u=>|s*⟪ξ,Z u⟫-t|≤r)).le.trans hsmall) (by
      intro i u hu
      obtain ⟨x,hg,ht⟩:=witness μ G T i u hu
      have hZ:‖Z u-c i‖≤D:=by simpa only [hg,ht] using hD x
      have hi:row μ G T i≠0:=ne_of_gt ((lt_of_le_of_ne measureReal_nonneg hu.symm).trans_le
        (single_le_sum (s:=univ) (f:=mass μ G T i) (fun _ _=>measureReal_nonneg) (mem_univ u)))
      have hB:=within μ G T Z c D hD i hi
      have hdiff:‖Z u-mean μ G T Z i‖≤2*D:=by
        have H:=dist_triangle (Z u) (c i) (mean μ G T Z i)
        simp only [dist_eq_norm] at H;rw [norm_sub_rev (c i)] at H;linarith
      rw [←mul_sub,←inner_sub_right,abs_mul,abs_of_nonneg hs]
      have H:|⟪ξ,Z u-mean μ G T Z i⟫|≤2*D:= (abs_real_inner_le_norm ξ _).trans (by simpa only [hξ,one_mul] using hdiff)
      exact (mul_le_mul_of_nonneg_left H hs).trans_eq (by ring)) hrem
  change r^2/8≤∑ i,row μ G T i*(s*⟪ξ,mean μ G T Z i⟫-t)^2 at hq
  simpa only [row_eq μ G hG T hT] using hq
#print axioms spread
end ConditionalPowers.ActualBlockSpread
