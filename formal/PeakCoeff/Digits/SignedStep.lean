import PeakCoeff.Digits.Calibration

/-! A certificate usable at every step, including the sign transition
through zero. Equality forces one of the two directed optimal edges. -/

noncomputable section
namespace PeakDigits
open Real Set

def correction (s : ℕ) (δ z : ℝ) :=
  if 0≤z then potential s δ z else potential s (-δ) (-z)

def cost (s : ℕ) (δ z w : ℝ) :=
  cos (contact s)*cos δ - cos (z+δ) + correction s δ w - correction s δ z

theorem cost_bound {s : ℕ} {δ z w : ℝ} (hs : 3≤s) (hd : Certified s δ)
    (hz : |z|≤π) (hw : |w|≤π) (ht : π≤|s*z-w|) :
    0≤cost s δ z w ∧ (cost s δ z w=0 → |z|=contact s ∧ w= -z) := by
  unfold cost correction
  by_cases h : 0≤z
  · rw [if_pos h,abs_of_nonneg h] at *
    by_cases h' : 0≤w
    · rw [if_pos h']
      rw [abs_of_nonneg h'] at hw
      have hp := hd.1.same_strict hs ⟨h,hz⟩ ⟨h',hw⟩ ht
      exact ⟨hp.le,fun he => (hp.ne' he).elim⟩
    · rw [if_neg h']
      have hw' := le_of_not_ge h'
      rw [sub_eq_add_neg,abs_of_nonneg (add_nonneg
        (mul_nonneg (Nat.cast_nonneg s) h) (neg_nonneg.mpr hw'))] at ht
      obtain ⟨hp,he⟩ := hd.1.flip_bound hs ⟨h,hz⟩ ht
      refine ⟨hp,fun h0 => ?_⟩
      obtain ⟨ha,hb⟩ := he h0
      exact ⟨ha,by linarith⟩
  · have hz' := le_of_not_ge h
    rw [if_neg h,abs_of_nonpos hz']
    rw [abs_of_nonpos hz'] at hz
    have hc : cos (z+δ)=cos (-z + -δ) := by rw [←neg_add,cos_neg]
    rw [hc,←cos_neg δ]
    by_cases h' : 0≤w
    · rw [if_pos h']
      rw [abs_of_nonpos (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos
        (Nat.cast_nonneg s) hz').trans h')),neg_sub,sub_eq_add_neg,←mul_neg,add_comm] at ht
      obtain ⟨hp,he⟩ := hd.2.flip_bound hs ⟨neg_nonneg.mpr hz',hz⟩ ht
      rw [neg_neg] at hp he
      refine ⟨hp,fun h0 => ?_⟩
      obtain ⟨ha,hb⟩ := he h0
      exact ⟨ha,hb.trans ha.symm⟩
    · rw [if_neg h']
      have hw' := le_of_not_ge h'
      rw [abs_of_nonpos hw'] at hw
      have hk : π≤|(s:ℝ)*(-z)- -w| := by
        rw [mul_neg,←neg_sub',abs_neg]
        exact ht
      have hp := hd.2.same_strict hs ⟨neg_nonneg.mpr hz',hz⟩ ⟨neg_nonneg.mpr hw',hw⟩ hk
      exact ⟨hp.le,fun he => (hp.ne' he).elim⟩

theorem correction_bound (s : ℕ) (δ : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ z : ℝ, |z|≤π → |correction s δ z|≤C := by
  have h (η : ℝ) : ∃ B : ℝ, 0≤B ∧ ∀ t∈Icc 0 π, |potential s η t|≤B := by
    obtain ⟨x,_,hx⟩ := (isCompact_Icc (a:=0) (b:=π)).exists_isMaxOn
      (Set.nonempty_Icc.2 pi_pos.le) (f:=fun t => |potential s η t|)
      (by unfold potential; fun_prop)
    exact ⟨_,abs_nonneg _,fun _ ht => hx ht⟩
  obtain ⟨a,ha,ha'⟩ := h δ
  obtain ⟨b,_,hb'⟩ := h (-δ)
  refine ⟨max a b,ha.trans (le_max_left _ _),fun z hz => ?_⟩
  unfold correction
  split_ifs with h
  · exact (ha' _ ⟨h,(le_abs_self _).trans hz⟩).trans (le_max_left _ _)
  · exact (hb' _ ⟨neg_nonneg.mpr (le_of_not_ge h),(neg_le_abs _).trans hz⟩).trans
      (le_max_right _ _)

end PeakDigits
