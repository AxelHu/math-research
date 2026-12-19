import ConditionalPowers.SupportedBlockVariance
import ConditionalPowers.StoppedHistoryTests
import Mathlib.Tactic
noncomputable section
open Set Finset MeasureTheory
open scoped Classical RealInnerProductSpace
namespace ConditionalPowers.ActualBlockCenters
variable {X U I V:Type*} [MeasurableSpace X] [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U]
  [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Work on the actual probability before deletion, including the
case of the double cell/parent conditioning. The two labels need not
have the same alphabet. -/
def mass (μ:Measure X) (G:X→I) (T:X→U) (i:I) (u:U):ℝ:=μ.real ((fun x=>(G x,T x)) ⁻¹' {(i,u)})

theorem event (μ:Measure X) [IsFiniteMeasure μ] (G:X→I) (hG:Measurable G) (T:X→U) (hT:Measurable T)
    (E:I→U→Prop) : (∑ i,∑ u,if E i u then mass μ G T i u else 0)=μ.real {x|E (G x) (T x)} := by
  classical
  let f:=fun x=>(G x,T x)
  let S:=univ.filter (fun z:I×U=>E z.1 z.2)
  have h:=sum_measureReal_preimage_singleton (μ:=μ) (f:=f) S (fun z _=>(hG.prodMk hT) (measurableSet_singleton z))
  have hs:f ⁻¹' (S:Set _)={x|E (G x) (T x)}:=by ext x;simp [f,S]
  rw [hs] at h
  simpa only [S,sum_filter,Fintype.sum_prod_type,f,mass] using h

def row (μ:Measure X) (G:X→I) (T:X→U) (i:I):ℝ:=∑ u,mass μ G T i u
def mean (μ:Measure X) (G:X→I) (T:X→U) (Z:U→V) (i:I):V:=∑ u,(mass μ G T i u/row μ G T i) • Z u

theorem row_eq (μ:Measure X) [IsFiniteMeasure μ] (G:X→I) (hG:Measurable G) (T:X→U) (hT:Measurable T) (i:I) :
    row μ G T i=μ.real (G ⁻¹' {i}) := by
  simpa only [←ite_sum_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,row] using event μ G hG T hT (fun j _=>j=i)

theorem sum_row (μ:Measure X) [IsProbabilityMeasure μ] (G:X→I) (hG:Measurable G) (T:X→U) (hT:Measurable T) :
    ∑ i,row μ G T i=1 := by
  simpa only [if_true,Set.setOf_true,probReal_univ,row] using event μ G hG T hT (fun _ _=>True)

omit [MeasurableSpace U] [MeasurableSingletonClass U] [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem centered (μ:Measure X) (G:X→I) (T:X→U) (Z:U→V) (i:I) (ξ:V) (s:ℝ) :
    ∑ u,mass μ G T i u*(s*⟪ξ,Z u⟫-s*⟪ξ,mean μ G T Z i⟫)=0 := by
  classical
  let p:=mass μ G T i
  let q:=row μ G T i
  have hp u:0≤p u:=measureReal_nonneg
  by_cases hq:q=0
  · have hz u:p u=0:=le_antisymm ((single_le_sum (s:=univ) (f:=p) (fun t _=>hp t) (mem_univ u)).trans hq.le) (hp u)
    change (∑ u,p u*(_-_))=0;simp [hz]
  have h (u:U):p u*(s*⟪ξ,Z u⟫)=q*(s*((p u/q)*⟪ξ,Z u⟫)):=by field_simp
  change (∑ u,p u*(s*⟪ξ,Z u⟫-s*⟪ξ,∑ v,(p v/q) • Z v⟫))=0
  simp only [inner_sum,real_inner_smul_right,mul_sub,sum_sub_distrib,←sum_mul,h,←mul_sum];exact sub_self _
#print axioms event
#print axioms row_eq
#print axioms centered
end ConditionalPowers.ActualBlockCenters
