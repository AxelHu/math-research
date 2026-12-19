import ConditionalPowers.SourceGeometryData
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Metric
namespace ConditionalPowers.ClippedProductLaw
open StoppedDoubleDeletion
open OrdinaryStop TransferStops StoppedAffineProduct StoppedActiveCells BernoulliPrepend
  StoppedTailClipping StoppedFrameBounds PrefixLocationBound
variable {I : Type*} [Fintype I] [DecidableEq I] {A : I→Type*}
  [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
  {T : I→Type*} [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)]
  [∀ i,MeasurableSpace (T i)] [∀ i,BorelSpace (T i)] [∀ i,SecondCountableTopology (T i)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]


theorem observed (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (L : ∀ i,A i→T i→L[ℝ] T i) (b : ∀ i,A i→T i) (code : ∀ i,(ℕ→A i)→T i) (hE : ∀ i,Measurable (code i))
    (rec : ∀ i x,code i x=b i (x 0)+L i (x 0) (code i (fun j=>x (j+1))))
    (d : ∀ i,A i→ℝ) (M : ℝ) (hM : 0<M) (N : I→ℕ) (hN : ∀ i x,Real.log M≤elapsed (d i) x (N i))
    (pad : ∀ i,A i) (R : ℝ) (hr : ∀ a:Addr A,‖fun i=>code i (a i)‖≤R)
    (emb : (∀ i,T i)→L[ℝ] F) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] (Q : F→L[ℝ]V) :
    let μ := addressLaw p
    let ξ := μ.map (fun a:Addr A=>fun i=>code i (a i))
    let W := read d (fun _=>Real.log M) N hN pad
    let pw := fun w=>μ.real (W ⁻¹' {w})
    let b₀ := fun w=>emb (shift L b N pad w)
    let v := fun w x=>emb (frame L M N pad w (clip R x))
    (∀ w,0≤pw w) ∧ ∑ w,pw w=1 ∧
    ξ.map (Q ∘ emb)=mixture pw ξ (fun w x=>Q (b₀ w+M⁻¹ • v w x)) := by
  intro μ ξ W pw b₀ v
  obtain ⟨h1,h2,h3⟩ := mixture_law p L b code hE rec d M hM N hN pad (Q ∘ emb) (Q.continuous.measurable.comp emb.continuous.measurable)
  refine ⟨h1,h2,h3.trans ?_⟩
  unfold mixture
  apply Finset.sum_congr rfl
  intro w _
  congr 1
  apply Measure.map_congr
  filter_upwards [SourceGeometryData.support p code hE R hr] with x hx
  simp [b₀,v,Function.comp_apply,clip,if_pos hx]

#print axioms observed
end ConditionalPowers.ClippedProductLaw
