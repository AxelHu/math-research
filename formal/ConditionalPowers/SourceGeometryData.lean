import ConditionalPowers.PrefixLocationBound
import ConditionalPowers.StoppedFloorCells
import ConditionalPowers.StoppedTailClipping
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Metric
namespace ConditionalPowers.SourceGeometryData
open OrdinaryStop TransferStops StoppedAffineProduct StoppedActiveCells BernoulliPrepend
  StoppedTailClipping StoppedFrameBounds PrefixLocationBound
variable {I : Type*} [Fintype I] [DecidableEq I] {A : I→Type*}
  [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
  {T : I→Type*} [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)]
  [∀ i,MeasurableSpace (T i)] [∀ i,BorelSpace (T i)] [∀ i,SecondCountableTopology (T i)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]

omit [DecidableEq I] [∀ i,Fintype (A i)] [∀ i,MeasurableSingletonClass (A i)] [∀ i,NormedSpace ℝ (T i)] in
theorem support (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (code : ∀ i,(ℕ→A i)→T i) (hE : ∀ i,Measurable (code i)) (R : ℝ)
    (hR : ∀ a:Addr A, ‖fun i=>code i (a i)‖≤R) :
    ∀ᵐ x ∂(addressLaw p).map (fun a:Addr A=>fun i=>code i (a i)),‖x‖≤R := by
  let E := fun a:Addr A=>fun i=>code i (a i)
  have hm : Measurable E := measurable_pi_lambda _ fun i=>(hE i).comp (measurable_pi_apply i)
  exact (ae_map_iff hm.aemeasurable (measurableSet_le continuous_norm.measurable measurable_const)).mpr
    (Filter.Eventually.of_forall hR)

theorem bounded (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (L : ∀ i,A i→T i→L[ℝ] T i) (b : ∀ i,A i→T i) (code : ∀ i,(ℕ→A i)→T i)
    (rec : ∀ i x,code i x=b i (x 0)+L i (x 0) (code i (fun j=>x (j+1))))
    (d : ∀ i,A i→ℝ) (hL : ∀ i a x,‖L i a x‖=Real.exp (-d i a)*‖x‖)
    (M : ℝ) (hM : 1≤M) (N : I→ℕ) (hN : ∀ i x,Real.log M≤elapsed (d i) x (N i))
    (pad : ∀ i,A i) (R : ℝ) (hR : 0≤R) (hr : ∀ a : Addr A, ‖fun i=>code i (a i)‖≤R)
    (emb : (∀ i,T i)→L[ℝ] F) (k : ℕ) (P : F→L[ℝ] EuclideanSpace ℝ (Fin k))
    (h : Words A N→ℝ) (hh : ∀ w,0≤h w) :
    let μ := addressLaw p
    let W := read d (fun _=>Real.log M) N hN pad
    let b₀ := fun w=>emb (shift L b N pad w)
    let v := fun w x=>emb (frame L M N pad w (clip R x))
    let z := fun w=>M • P (b₀ w)
    let lab := StoppedFloorCells.label z
    (∀ w,h w≤μ.real (W ⁻¹' {w})) →
    Measurable (Function.uncurry v) ∧ ∀ c : StoppedFloorCells.labels z,
      let S := active lab h c
      (∀ w:S, ‖b₀ w.val‖≤‖emb‖*(2*R)) ∧ (∀ (w:S) x,‖v w.val x‖≤‖emb‖*R) ∧
      (∀ w:S,‖M • P (b₀ w)-StoppedFloorCells.center c.val‖≤Real.sqrt k) := by
  classical
  intro μ W b₀ v z lab hle
  have hm (w : Words A N) : Continuous (frame L M N pad w) := by
    apply continuous_pi
    intro i
    exact continuous_const.smul ((ClockFrames.wordLinear (L i) (w i).1.val (complete N pad w i)).continuous.comp (continuous_apply i))
  refine ⟨measurable_from_prod_countable_right (fun w=>emb.continuous.measurable.comp ((hm w).measurable.comp (measurable_clip R))),?_⟩
  intro c
  refine ⟨?_,?_,fun w=>StoppedFloorCells.cell_radius z h c w⟩
  · intro w
    have h' : 0<h w := lt_of_le_of_ne (hh _) (Ne.symm (mem.mp w.property).2)
    have hn : (W ⁻¹' {w.val}).Nonempty := by
      by_contra hno
      have := h'.trans_le (hle w)
      simp only [not_nonempty_iff_eq_empty.mp hno,measureReal_empty,lt_self_iff_false] at this
    obtain ⟨a,ha⟩ := hn
    have he : W a=w.val := ha
    exact (emb.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (he ▸ location L b code rec d hL M hM N hN pad R hr a) emb.opNorm_nonneg)
  · intro w x
    have hc := active_contracting p L d hL M (by linarith) N hN pad lab h hh c w (hle _) (clip R x)
    exact (emb.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hc.trans (StoppedTailClipping.bounded R hR x)) emb.opNorm_nonneg)

#print axioms bounded
end ConditionalPowers.SourceGeometryData
