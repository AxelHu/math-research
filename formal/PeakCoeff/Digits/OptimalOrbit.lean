import PeakCoeff.Digits.SignedStep
import PeakCoeff.Digits.Principal

/-! Realizing the alternating extremizer and characterizing equality
at every edge. -/

noncomputable section
namespace PeakDigits
open Real

variable {s m : ℕ} (hs : 3≤s)
include hs

theorem contact_strict : |contact s|<π := by
  rw [abs_of_pos (contact_pos s)]
  linarith [contact_le hs,pi_pos]

theorem flip_contact (hm : Odd m) {z : ℝ} (hz : |z|=contact s) :
    principal (s*z+m*π) = -z := by
  have hp := contact_pos s
  obtain ⟨k,hk⟩ := hm
  have he : (m:ℝ)=2*(k:ℝ)+1 := by exact_mod_cast hk
  rcases (abs_eq hp.le).mp hz with h|h
  · rw [h,he,show (s:ℝ)*contact s+(2*(k:ℝ)+1)*π =
      -contact s + (((k:ℤ)+1:ℤ):ℝ)*(2*π) by push_cast; linarith only [contact_eq s]]
    rw [principal_congr,principal_small (by rw [abs_neg]; exact contact_strict hs)]
  · rw [h,he,show (s:ℝ)* -contact s+(2*(k:ℝ)+1)*π =
      contact s + ((k:ℤ):ℝ)*(2*π) by push_cast; linarith only [contact_eq s]]
    rw [principal_congr,principal_small (contact_strict hs),neg_neg]

theorem cost_contact (δ : ℝ) {z : ℝ} (hz : |z|=contact s) : cost s δ z (-z)=0 := by
  have hp := contact_pos s
  have ht (η : ℝ) : excess s η (-η) (contact s) (contact s) = 0 := by
    rw [flip_identity hs,gap_zero,show (s:ℝ)*contact s + contact s - π=0
      by linarith only [contact_eq s],mul_zero,add_zero]
  rcases (abs_eq hp.le).mp hz with h|h
  · rw [h]
    simp only [cost,correction,if_pos hp.le,if_neg (not_le.mpr (neg_neg_of_pos hp)),neg_neg]
    exact ht δ
  · rw [h,neg_neg]
    have hh := ht (-δ)
    unfold excess at hh
    rw [cos_neg,neg_neg,show contact s + -δ = -(-contact s + δ) by ring,cos_neg] at hh
    simp only [cost,correction,if_pos hp.le,if_neg (not_le.mpr (neg_neg_of_pos hp)),neg_neg]
    exact hh

theorem principal_orbit (hm : Odd m) (n : ℕ) :
    |principal (orbit s m n (contact s+m*angle s))| = contact s := by
  induction n with
  | zero =>
    rw [orbit,pow_zero,one_mul,add_sub_cancel_right,
      principal_small (contact_strict hs),abs_of_pos (contact_pos s)]
  | succ n ih =>
    rw [next_angle hs,flip_contact hs hm ih,abs_neg,ih]

theorem optimal_orbit (hm : Odd m) (δ : ℝ) :
    ∃ x : ℝ,∀ n : ℕ, cost s δ (principal (orbit s m n x))
      (principal (orbit s m (n+1) x))=0 := by
  refine ⟨contact s+m*angle s,fun n => ?_⟩
  have hz := principal_orbit hs hm n
  rw [next_angle hs,flip_contact hs hm hz,cost_contact hs δ hz]

theorem even_orbit (hm : Even m) (n : ℕ) :
    principal (orbit s m n (m*angle s))=0 := by
  induction n with
  | zero =>
    rw [orbit,pow_zero,one_mul,sub_self,principal_small (by simpa using pi_pos)]
  | succ n ih =>
    rw [next_angle hs,ih,mul_zero]
    obtain ⟨k,hk⟩ := hm
    have he : (m:ℝ)=(k:ℝ)+k := by exact_mod_cast hk
    rw [show (m:ℝ)*π = ((k:ℤ):ℝ)*(2*π) by push_cast; rw [he]; ring]
    rw [principal_congr,principal_small (by simpa using pi_pos)]

end PeakDigits
