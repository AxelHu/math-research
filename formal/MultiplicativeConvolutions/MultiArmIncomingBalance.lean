import MultiplicativeConvolutions.ClockHaarDensity
import MultiplicativeConvolutions.RenewalIncomingBalance

/-! Incoming density of the true signed-clock transition, before
integrating the translated test function against Haar. -/
noncomputable section
namespace MultiplicativeConvolutions.MultiArmIncomingBalance

open MeasureTheory Set
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalWordMass
open MultiplicativeConvolutions.RenewalIncomingBalance
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.ClockHaarDensity
open scoped Classical ENNReal BigOperators

variable {J : Type*} {I : Type*} [Fintype I] {n : I→ℕ}

def Words (n : I→ℕ) (N : ℕ) := ∀ i,↥(boundedWords (Fin (n i)) N)

instance wordsFintype (N : ℕ) : Fintype (Words n N) := by
  unfold Words
  infer_instance

theorem wordWeight_nonneg (p : J→ℝ) (hp : ∀ j,0≤p j) (w : List J) : 0≤wordWeight p w := by
  induction w with
  | nil => simp [wordWeight]
  | cons j w ih =>
    change 0≤p j*wordWeight p w
    exact mul_nonneg (hp j) ih

def incomingArm [Fintype J] (p d : J→ℝ) (u t : ℝ) (w : List J) : ℝ≥0∞ :=
  if 0≤u ∧ enters d u t w then ENNReal.ofReal (wordWeight p w*survive p d (u+t-duration d w)) else 0

theorem incomingArm_sum [Fintype J] (p d : J→ℝ) (hp : ∀ j,0≤p j) (hp1 : ∑ j,p j=1)
    {a : ℝ} (ha : 0<a) (hA : ∀ j,a≤d j) (N : ℕ) (t u : ℝ)
    (ht : 0≤t) (hN : t<(N+1:ℝ)*a) :
    (∑ w : ↥(boundedWords J (N+1)),incomingArm p d u t w.val) =
      if 0≤u then ENNReal.ofReal (survive p d u) else 0 := by
  by_cases hu : 0≤u
  · rw [if_pos hu,←original_word_renewal_balance p d hp1 ha hA N hu ht hN]
    rw [Finset.sum_coe_sort]
    rw [ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl
      intro w _
      by_cases hw : enters d u t w
      · simp [incomingArm,hu,hw]
      · simp [incomingArm,hw]
    · intro w _
      split
      · exact mul_nonneg (wordWeight_nonneg p hp w) (survive_nonneg_le_one p d hp hp1 _).1
      · exact le_rfl
  · simp [incomingArm,hu]

def incomingWords (s : ∀ i,Fin (n i)→ℝ) (p : ∀ i,Fin (n i)→ℝ)
    (t : ℝ) (v : clockGroup s) {N : ℕ} (w : Words n N) : ℝ≥0∞ :=
  ∏ i,incomingArm (p i) (clockDuration (s i)) (delay s i v) t (w i).val

theorem incomingWords_sum (s : ∀ i,Fin (n i)→ℝ) (p : ∀ i,Fin (n i)→ℝ)
    (hp : ∀ i j,0≤p i j) (hp1 : ∀ i,∑ j,p i j=1)
    {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
    (N : ℕ) (t : ℝ) (ht : 0≤t) (hN : t<(N+1:ℝ)*a) (v : clockGroup s) :
    (∑ w : Words n (N+1),incomingWords s p t v w)=density s p v := by
  simp only [incomingWords,density]
  change (∑ w : ∀ i,↥(boundedWords (Fin (n i)) (N+1)),∏ i,
    incomingArm (p i) (clockDuration (s i)) (delay s i v) t (w i).val)=_
  let F (i : I) (w : ↥(boundedWords (Fin (n i)) (N+1))) :=
    incomingArm (p i) (clockDuration (s i)) (delay s i v) t w.val
  change (∑ w : ∀ i,↥(boundedWords (Fin (n i)) (N+1)),∏ i,F i (w i))=_
  rw [←Fintype.prod_sum F]
  have he (i : I) := incomingArm_sum (p i) (clockDuration (s i)) (hp i) (hp1 i)
    ha (hA i) N t (delay s i v) ht hN
  simp_rw [F,he]
  by_cases hu : ∀ i,0≤delay s i v
  · rw [if_pos hu]
    simp only [if_pos (hu _)]
    exact (ENNReal.ofReal_prod_of_nonneg (fun i _ =>
      (survive_nonneg_le_one _ _ (hp i) (hp1 i) _).1)).symm
  · rw [if_neg hu]
    push Not at hu
    obtain ⟨i,hi⟩ := hu
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg (not_le.mpr hi))

end MultiplicativeConvolutions.MultiArmIncomingBalance
