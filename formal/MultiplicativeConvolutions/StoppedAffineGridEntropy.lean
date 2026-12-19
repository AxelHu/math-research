import MultiplicativeConvolutions.IndependentObservationFibers
import MultiplicativeConvolutions.ActualGridEntropyComparison

/-! The paper's pointwise-calendar entropy inequality for a genuinely
independent stopped affine split. It compares the actual coarse and
fine quantizations, then identifies the fine label given the consumed
word with a translated observation of the true independent tail. -/
noncomputable section
namespace MultiplicativeConvolutions.StoppedAffineGridEntropy

open Filter MeasureTheory Set
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.ActualObservationChain
open MultiplicativeConvolutions.IndependentObservationFibers
open MultiplicativeConvolutions.ActualGridEntropyComparison
open MultiplicativeConvolutions.ShiftedGridEntropySuperadditivity
open scoped Classical ENNReal BigOperators

variable {X Y W I : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace W]
  [MeasurableSingletonClass W] [Fintype W] [Fintype I]

theorem affine_stopped_entropy_superadditivity
    (Q : Measure X) [IsProbabilityMeasure Q] (P : Measure W) [IsProbabilityMeasure P]
    (R : Measure Y) [IsProbabilityMeasure R]
    (w : X→W) (hw : Measurable w) (v : X→Y) (hv : Measurable v)
    (hsplit : Q.map (fun x=>(w x,v x))=P.prod R)
    (F : X→I→ℝ) (hF : Measurable F) (U : Y→I→ℝ) (hU : Measurable U)
    (center : W→I→ℝ) {q r : ℝ} (hq : 0<q) (hr : 1≤r)
    (haffine : ∀ᵐ x ∂Q,∀ i,F x i=center (w x) i+q⁻¹*U (v x) i)
    (D K L M : ℕ) (hD : ∀ y i,|U y i|≤D)
    (hK : ∀ᵐ x ∂Q,∀ i,-(K:ℝ)≤q*F x i ∧ q*F x i≤(K:ℝ))
    (hL : ∀ᵐ x ∂Q,∀ i,-(L:ℝ)≤q*r*F x i ∧ q*r*F x i≤(L:ℝ))
    (hT : ∀ᵐ y ∂R,∀ a i,-(L:ℝ)≤r*U y i+q*r*center a i ∧ r*U y i+q*r*center a i≤(L:ℝ))
    (hM : ∀ᵐ y ∂R,∀ i,-(M:ℝ)≤r*U y i ∧ r*U y i≤(M:ℝ)) :
    obsEntropy Q (fun x=>floorWord L (fun i=>q*r*F x i))≥
      obsEntropy Q (fun x=>floorWord K (fun i=>q*F x i))+
      obsEntropy R (fun y=>floorWord M (fun i=>r*U y i))
      -Real.log ((2*(D+1)+1)^(Fintype.card I):ℕ)-2*Real.log (5^(Fintype.card I):ℕ) := by
  let f := fun x=>floorWord K (fun i=>q*F x i)
  let g := fun x=>floorWord L (fun i=>q*r*F x i)
  let G (a : W) (y : Y) := floorWord L (fun i=>r*U y i+q*r*center a i)
  let T := fun y=>floorWord M (fun i=>r*U y i)
  have hc : ∀ᵐ x ∂Q,∀ i,|q*F x i-q*center (w x) i|≤D := by
    filter_upwards [haffine] with x hx i
    have he : q*F x i-q*center (w x) i=U (v x) i := by
      rw [hx i]
      field_simp
      ring
    rw [he]
    exact hD _ _
  have hs := shifted_grid_prefix_superadditivity Q F hF w hw hq.le
    (mul_pos hq (by linarith)) (by nlinarith [mul_nonneg hq.le (sub_nonneg.mpr hr)])
    (fun _=>0) (fun _=>0) D K L center hc
    (by simpa only [add_zero] using hK) (by simpa only [add_zero] using hL)
  simp only [add_zero] at hs
  change obsEntropy Q g≥obsEntropy Q f+
      (∑ a,obsWeight Q w a*obsEntropy (fiberLaw Q w a) g)
      -Real.log ((2*(D+1)+1)^(Fintype.card I):ℕ)-Real.log (5^(Fintype.card I):ℕ) at hs
  have hG (a : W) : Measurable (G a) :=
    (measurable_floorWord L).comp <| measurable_pi_lambda _ fun i=>
      (measurable_const.mul ((measurable_pi_apply i).comp hU)).add measurable_const
  have hEq : ∀ᵐ x ∂Q,g x=G (w x) (v x) := by
    filter_upwards [haffine] with x hx
    unfold g G
    congr 1
    funext i
    rw [hx i]
    field_simp
    ring
  rw [conditional_obsEntropy_tail Q w hw v hv P R hsplit g G hG hEq] at hs
  have hTail (a : W) : obsEntropy R T-Real.log (5^(Fintype.card I):ℕ)≤obsEntropy R (G a) := by
    have h := grid_shift_entropy_close R U hU (show 0<r by linarith) (fun _=>0)
      (fun i=>q*r*center a i) M L (by simpa only [add_zero] using hM)
      (hT.mono fun _ hy=>hy a)
    simp only [add_zero] at h
    change |obsEntropy R (G a)-obsEntropy R T|≤Real.log (5^(Fintype.card I):ℕ) at h
    linarith only [(abs_le.mp h).1]
  have hh : obsEntropy R T-Real.log (5^(Fintype.card I):ℕ)≤
      ∑ a,(P {a}).toReal*obsEntropy R (G a) := by
    have hMass : ∑ a,(P {a}).toReal=1 := by
      rw [←ENNReal.toReal_sum (fun a _=>measure_ne_top P {a}),sum_measure_singleton]
      simp
    calc
      _ = (∑ a,(P {a}).toReal)*(obsEntropy R T-Real.log (5^(Fintype.card I):ℕ)) := by rw [hMass,one_mul]
      _ = ∑ a,(P {a}).toReal*(obsEntropy R T-Real.log (5^(Fintype.card I):ℕ)) := by rw [Finset.sum_mul]
      _ ≤ _ := Finset.sum_le_sum fun a _=>mul_le_mul_of_nonneg_left (hTail a) ENNReal.toReal_nonneg
  change obsEntropy Q g ≥ obsEntropy Q f+obsEntropy R T
      -Real.log ((2*(D+1)+1)^(Fintype.card I):ℕ)-2*Real.log (5^(Fintype.card I):ℕ)
  linarith only [hs,hh]

end MultiplicativeConvolutions.StoppedAffineGridEntropy
