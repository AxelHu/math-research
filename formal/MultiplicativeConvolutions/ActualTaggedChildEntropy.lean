import MultiplicativeConvolutions.ReportPredictionFano
import MultiplicativeConvolutions.DyadicChildBits
import MultiplicativeConvolutions.SuccessiveBitMistakes

/-! The entropy increment of the actual, unbounded (count,integer grid)
report is controlled by the error of the within-parent predictor. -/
noncomputable section
namespace MultiplicativeConvolutions.ActualTaggedChildEntropy
open Set
open MultiplicativeConvolutions.FiniteReportEntropy
open MultiplicativeConvolutions.ReportPredictionFano
open MultiplicativeConvolutions.DyadicShiftPermutation
open MultiplicativeConvolutions.DyadicChildBits
open MultiplicativeConvolutions.ExchangeShiftGeometry
open scoped Classical BigOperators

variable {W T J : Type*} [Fintype W] [Fintype J]

theorem tagged_child_entropy (p : W→ℝ) (hp : ∀ w,0≤p w) (h1 : ∑ w,p w=1)
    (key : W→T) (X : W→J→ℝ) (q : ℕ) (hq : Odd q) (i : Fin q)
    (r : ℝ) (hr : 0<r) (hr' : r<1) (predict : T×(J→ℤ)→W) :
    let j := doubleShift q hq i
    let u := fun w=>shiftLabel q i (X w)
    let v := fun w=>shiftLabel q j (fun k=>2*X w k)
    let f := fun w=>(key w,u w)
    H p (fun w=>(key w,v w))-H p f ≤ -Real.log (1-r)+
      (∑ w,if v w≠v (predict (f w)) then p w else 0)*
      ((Fintype.card J:ℝ)*Real.log 2-Real.log r) := by
  intro j u v f
  let g (w : W) (k : J) := parity (v w k)
  have he : H p (fun w=>(key w,v w))=H p (fun w=>(f w,g w)) := by
    apply H_fibers
    intro w z
    have hh : v w=v z ↔ u w=u z ∧ g w=g z := vector_child_fibers q hq i (X w) (X z)
    change (key w,v w)=(key z,v z) ↔ ((key w,u w),g w)=((key z,u z),g z)
    simp only [Prod.mk.injEq,hh,and_assoc]
  have hBits : Real.log (Fintype.card (J→Bool))=(Fintype.card J:ℝ)*Real.log 2 := by
    simp only [Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  rw [he]
  have hf := report_prediction_cost p hp h1 f g (fun z=>g (predict z)) r hr hr'
  rw [hBits] at hf
  apply hf.trans
  have hm : (∑ w,if g w≠g (predict (f w)) then p w else 0)≤
      ∑ w,if v w≠v (predict (f w)) then p w else 0 := by
    apply Finset.sum_le_sum
    intro w _
    by_cases h : v w=v (predict (f w))
    · have hg : g w=g (predict (f w)) := congrArg (fun z : J→ℤ=>fun k=>parity (z k)) h
      simp [h,hg]
    · rw [if_pos h]
      split <;> first | exact hp _ | exact le_rfl
  have hC : 0≤(Fintype.card J:ℝ)*Real.log 2-Real.log r := by
    have hlog := Real.log_nonpos hr.le hr'.le
    have htwo : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
    exact sub_nonneg.mpr (hlog.trans (mul_nonneg (Nat.cast_nonneg _) htwo))

  apply add_le_add (le_refl (-Real.log (1-r)))
  apply mul_le_mul_of_nonneg_right _ hC
  apply le_trans _ hm
  apply Finset.sum_le_sum
  intro w _
  by_cases hw : g w=g (predict (f w)) <;> simp [hw]

end MultiplicativeConvolutions.ActualTaggedChildEntropy
