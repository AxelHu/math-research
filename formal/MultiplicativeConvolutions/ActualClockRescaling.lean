import MultiplicativeConvolutions.CompactSubsystemCoding
import MultiplicativeConvolutions.SetProductReduction
import MultiplicativeConvolutions.FirstClockCut
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The actual renewal stop transforms the coded real value into an
original-cylinder center plus the target common scale times a signed
diagonal factor with uniform lower and upper magnitude bounds. -/
noncomputable section
namespace MultiplicativeConvolutions.ActualClockRescaling
open Set Finset
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.FirstClockCut

variable {m : ℕ} {E : Set ℝ}

def prefixSlope (s : Fin m→ℝ) (w : ℕ→Fin m) (n : ℕ) : ℝ :=
  ∏ j∈Finset.range n,s (w j)

theorem code_at_prefix (C : CodingData E m) (w : ℕ→Fin m) (n : ℕ) :
    C.code w=wordMap C.S n w (C.code (fun j=>w (n+j))) := by
  induction n generalizing w with
  | zero => simp [wordMap]
  | succ n ih =>
    rw [C.code_shift w]
    have H : (fun j=> w (n+1+j))=(fun j=>tail w (n+j)) := by
      funext j
      unfold tail
      congr 1
      omega
    rw [H,wordMap,←ih (tail w)]

theorem prefix_affine (C : CodingData E m) (b s : Fin m→ℝ)
    (h : ∀ i z,(C.S i).map z=b i+s i*z) (w : ℕ→Fin m) (n : ℕ) (y z : ℝ) :
    wordMap C.S n w y=wordMap C.S n w z+prefixSlope s w n*(y-z) := by
  induction n generalizing y z with
  | zero => simp [wordMap,prefixSlope]
  | succ n ih =>
    rw [prefix_end,prefix_end,
      ih ((C.S (w n)).map y) ((C.S (w n)).map z),
      h (w n) y,h (w n) z]
    simp only [prefixSlope,Finset.prod_range_succ]
    ring

def clockDuration (s : Fin m→ℝ) (i : Fin m) : ℝ := -Real.log |s i|

theorem prefix_abs_slope (s : Fin m→ℝ) (hs : ∀ i,0 < |s i|)
    (w : ℕ→Fin m) (n : ℕ) :
    |prefixSlope s w n|=Real.exp (-elapsed (clockDuration s) w n) := by
  induction n with
  | zero => simp [prefixSlope,elapsed]
  | succ n ih =>
    have hR : prefixSlope s w (n+1)=prefixSlope s w n*s (w n) := Finset.prod_range_succ _ _
    rw [hR,abs_mul,ih,elapsed_succ,neg_add,Real.exp_add,clockDuration,neg_neg,Real.exp_log (hs _)]

theorem actual_stopped_clock_identity (C : CodingData E m) (b s : Fin m→ℝ)
    (h : ∀ i z,(C.S i).map z=b i+s i*z) (hs : ∀ i,0 < |s i|)
    {a B : ℝ} (ha : 0<a) (hA : ∀ i,a≤clockDuration s i)
    (hB0 : 0<B) (hB : ∀ i,clockDuration s i≤B)
    (w : ℕ→Fin m) {t : ℝ} (ht : 0≤t) :
    let n := firstCut (clockDuration s) ha hA w t
    let q := Real.exp (-t)
    let v := Real.exp t * prefixSlope s w n
    let z := wordMap C.S n w C.center
    z∈E ∧ Real.exp (-B)≤|v| ∧ |v|≤1 ∧
      C.code w=z+q*v*(C.code (fun j=>w (n+j))-C.center) := by
  intro n q v z
  have hO := clock_overshoot (clockDuration s) ha hA hB0 hB w ht
  have hR := firstCut_reaches (clockDuration s) ha hA w t
  change elapsed (clockDuration s) w n<t+B at hO
  change t≤elapsed (clockDuration s) w n at hR
  have hV : |v|=Real.exp (t-elapsed (clockDuration s) w n) := by
    dsimp [v]
    rw [abs_mul,abs_of_pos (Real.exp_pos t),prefix_abs_slope s hs,←Real.exp_add,sub_eq_add_neg]
  refine ⟨prefix_stays C.S n w C.center_mem,?_,?_,?_⟩
  · rw [hV,Real.exp_le_exp]
    linarith only [hO]
  · rw [hV,←Real.exp_zero,Real.exp_le_exp]
    linarith only [hR]
  · have e : q*v=prefixSlope s w n := by
      dsimp [q,v]
      rw [←mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
    rw [e]
    exact (code_at_prefix C w n).trans (prefix_affine C b s h w n _ C.center)


end MultiplicativeConvolutions.ActualClockRescaling
