import CutOverlaps.HistoryJetSolve
import CutOverlaps.HistoryJetSegment

/-! An outer word in the anchor coordinate has a common real
window. All derivative bounds are relative to its own scale. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Scaled
open Jet

variable {n d D : ℕ} {x y z R r K B M a b c h t η : ℝ} {F G H : ℝ → ℝ}

def size (F : ℝ → ℝ) := |deriv F 0|

def disk (R : ℝ) := Icc (-R) R

lemma center (pos : 0 < R) : (0:ℝ) ∈ disk R := ⟨neg_nonpos.mpr pos.le,pos.le⟩

lemma radius : x ∈ disk R ↔ |x| ≤ R := abs_le.symm

structure Shape (F : ℝ → ℝ) (R K : ℝ) (n : ℕ) : Prop where
  pos : 0 < R
  big : 1 ≤ K
  live : 0 < size F
  hol : AnalyticOnNhd ℝ F (disk R)
  bd : ∀ t ∈ disk R, Bound F t (n+1) (K * size F)
  low : ∀ t ∈ disk R, size F ≤ K * |deriv F t|

namespace Shape

variable (u : Shape F R K n)
include u

theorem kpos : 0 < K := zero_lt_one.trans_le u.big

theorem upper (hx : x ∈ disk R) : |deriv F x| ≤ K * size F := by
  simpa only [iteratedDeriv_one] using u.bd x hx 1 zero_lt_one (Nat.succ_pos n)

theorem sec (hx : x ∈ disk R) (hy : y ∈ disk R) :
    |F x - F y| ≤ K * size F * |x-y| ∧ size F * |x-y| ≤ K * |F x - F y| := by
  obtain ⟨t,ht,e⟩ := Jet.secant u.hol.differentiableOn hy hx
  rw [e,abs_mul,←mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_right (u.upper ht) (abs_nonneg _),
    mul_le_mul_of_nonneg_right (u.low _ ht) (abs_nonneg _)⟩

theorem inj : InjOn F (disk R) := by
  intro x hx y hy eq
  by_contra ne
  have lo := (u.sec hx hy).2
  rw [eq,sub_self,abs_zero,mul_zero] at lo
  exact (mul_pos u.live (abs_pos.mpr (sub_ne_zero.mpr ne))).not_ge lo

theorem onto (near : K * |y-F 0| < size F * R) :
    ∃ z ∈ Ioo (-R) R, F z = y := by
  have p := u.pos
  have le : -R ≤ R := by linarith
  have l : -R ∈ disk R := left_mem_Icc.mpr le
  have r : R ∈ disk R := right_mem_Icc.mpr le
  have z := center p
  have a := (u.sec l z).2
  have b := (u.sec r z).2
  rw [sub_zero,abs_neg,abs_of_pos p] at a
  rw [sub_zero,abs_of_pos p] at b
  have lo := lt_of_mul_lt_mul_left (near.trans_le a) u.kpos.le
  have hi := lt_of_mul_lt_mul_left (near.trans_le b) u.kpos.le
  obtain ⟨left,right⟩ := abs_lt.mp lo
  obtain ⟨lower,upper⟩ := abs_lt.mp hi
  have cont := u.hol.continuousOn
  rcases cont.strictMonoOn_of_injOn_Icc' le u.inj with inc|dec
  · rw [abs_of_neg (sub_neg.mpr (inc l z (neg_neg_of_pos p)))] at left
    rw [abs_of_pos (sub_pos.mpr (inc z r p))] at upper
    exact intermediate_value_Ioo le cont (show y ∈ Ioo (F (-R)) (F R) from
      ⟨by linarith,by linarith⟩)
  rw [abs_of_pos (sub_pos.mpr (dec l z (neg_neg_of_pos p)))] at right
  rw [abs_of_neg (sub_neg.mpr (dec z r p))] at lower
  exact intermediate_value_Ioo' le cont (show y ∈ Ioo (F R) (F (-R)) from
    ⟨by linarith,by linarith⟩)

end Shape
end CutOverlaps.History.Scaled
