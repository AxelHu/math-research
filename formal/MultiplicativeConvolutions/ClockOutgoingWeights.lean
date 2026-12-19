import MultiplicativeConvolutions.SignedHaarStationarity

/-! Identify the Haar-weighted translated incoming terms with the
actual finite word weights at the beginning of the clock step. -/
noncomputable section
namespace MultiplicativeConvolutions.ClockOutgoingWeights

open MeasureTheory Set
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalWordMass
open MultiplicativeConvolutions.RenewalIncomingBalance
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.ClockHaarDensity
open MultiplicativeConvolutions.MultiArmIncomingBalance
open MultiplicativeConvolutions.SignedHaarStationarity
open scoped Classical ENNReal BigOperators

variable {I : Type*} [Fintype I] {n : I→ℕ} {N : ℕ}

def cutGuard {J : Type*} (d : J→ℝ) (c t : ℝ) (w : List J) : Prop :=
  t≤c+duration d w ∧ ∀ j,w.reverse.head?=some j→c+duration d w-d j<t

def outgoingArm {J : Type*} (p d : J→ℝ) (c t : ℝ) (w : List J) : ℝ≥0∞ :=
  if cutGuard d c t w then ENNReal.ofReal (wordWeight p w) else 0

theorem incoming_guard_iff {J : Type*} (d : J→ℝ) (c t : ℝ) (w : List J) :
    let u := c+duration d w-t
    (0≤u ∧ enters d u t w) ↔ (0≤c ∧ cutGuard d c t w) := by
  dsimp only [enters,cutGuard]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨by linarith,by linarith,fun j hj => by linarith [h₂ j hj]⟩
  ·
    rintro ⟨h₁,h₂,h₃⟩
    exact ⟨by linarith,fun j hj => by linarith [h₃ j hj],by linarith⟩

theorem incomingArm_as_outgoing {J : Type*} [Fintype J] (p d : J→ℝ)
    (hp : ∀ j,0≤p j) (c t : ℝ) (w : List J) :
    incomingArm p d (c+duration d w-t) t w =
      (if 0≤c then ENNReal.ofReal (survive p d c) else 0)*outgoingArm p d c t w := by
  have he : c+duration d w-t+t-duration d w=c := by ring
  have hg := incoming_guard_iff d c t w
  dsimp only at hg
  simp only [incomingArm,hg,he]
  by_cases hc : 0≤c
  · by_cases hg : cutGuard d c t w
    · simp only [hc,hg,and_self,if_true,outgoingArm]
      rw [ENNReal.ofReal_mul (wordWeight_nonneg p hp w),mul_comm]
    · simp [hc,hg,outgoingArm]
  · simp [hc]

def kernel (s : ∀ i,Fin (n i)→ℝ) (p : ∀ i,Fin (n i)→ℝ)
    (N : ℕ) (t : ℝ) (f : clockGroup s→ℝ≥0∞) (v : clockGroup s) : ℝ≥0∞ :=
  ∑ w : Words n N,
    (∏ i,outgoingArm (p i) (clockDuration (s i)) (delay s i v) t (w i).val)*
      f (v+wordShift s t w)

theorem outgoingWords_factor (s : ∀ i,Fin (n i)→ℝ) (p : ∀ i,Fin (n i)→ℝ)
    (hp : ∀ i j,0≤p i j) (hp1 : ∀ i,∑ j,p i j=1)
    (t : ℝ) (v : clockGroup s) (w : Words n N) :
    outgoingWords s p t v w = density s p v *
      (∏ i,outgoingArm (p i) (clockDuration (s i)) (delay s i v) t (w i).val) := by
  unfold outgoingWords incomingWords
  have he (i : I) : delay s i (v+wordShift s t w) =
      delay s i v+duration (clockDuration (s i)) (w i).val-t := by
    change delay s i v+delay s i (wordShift s t w)=_
    rw [wordShift_delay]
    ring
  simp_rw [he,incomingArm_as_outgoing _ _ (hp _),Finset.prod_mul_distrib]
  congr 1
  unfold density
  by_cases hv : ∀ i,0≤delay s i v
  · rw [if_pos hv]
    simp only [if_pos (hv _)]
    exact (ENNReal.ofReal_prod_of_nonneg (fun i _ =>
      (survive_nonneg_le_one _ _ (hp i) (hp1 i) _).1)).symm
  · rw [if_neg hv]
    push Not at hv
    obtain ⟨i,hi⟩ := hv
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg (not_le.mpr hi))

theorem transitionIntegral_factor (s : ∀ i,Fin (n i)→ℝ) (p : ∀ i,Fin (n i)→ℝ)
    (hp : ∀ i j,0≤p i j) (hp1 : ∀ i,∑ j,p i j=1)
    (N : ℕ) (t : ℝ) (f : clockGroup s→ℝ≥0∞) (v : clockGroup s) :
    transitionIntegral s p N t f v=density s p v*kernel s p N t f v := by
  simp only [transitionIntegral,kernel,Finset.mul_sum,outgoingWords_factor s p hp hp1,mul_assoc]

end MultiplicativeConvolutions.ClockOutgoingWeights
