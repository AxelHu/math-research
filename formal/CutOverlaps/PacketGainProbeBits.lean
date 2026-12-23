import CutOverlaps.SplitInformation

/-! The price of a rare mistake. A single binary code predicts a mistake
with probability β q + δ, where q is the smaller branch. No lower bound
is needed on q. All logarithms here are measured in bits. -/

noncomputable section
open MeasureTheory Set CutOverlaps
namespace DistinctPressure.PacketGain.Probe
open Cells Decision

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {P V O F : Cells Ω} {A D E : Set Ω} {β δ ε : ℝ}


def overhead (x : ℝ) := x * (bits x + 5)

theorem overhead_nonneg (pos : 0 ≤ β) (small : β ≤ 1) : 0 ≤ overhead β :=
  mul_nonneg pos (add_nonneg (bits_nonneg pos small) (by norm_num))

private theorem bits_antitone {x y : ℝ} (hx : 0 < x) (xy : x ≤ y) : bits y ≤ bits x :=
  div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log hx xy)) log_two_pos.le

theorem usual {p : ℝ} (pos : 0 ≤ p) (small : p ≤ 1/2) :
    bits (1-p) ≤ 4*p := by
  have hp : 0 < 1-p := by linarith only [small]
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  have m : (1-p)⁻¹ ≤ 1+2*p := by
    rw [← one_div,div_le_iff₀ hp]
    nlinarith only [mul_nonneg pos (sub_nonneg.mpr small)]
  apply (div_le_iff₀ log_two_pos).mpr
  linarith only [h,m,mul_le_mul_of_nonneg_left half_le_log pos]

theorem prediction {z r m : ℝ} (positive : 0 < z) (rare : 2*z ≤ m)
    (sum : z+r = m) (hb : 0 < β) (hδ : 0 < δ)
    (tiny : β ≤ 1/2) (little : δ ≤ 1/4) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1/2 ∧
      (β*z + δ*r) * bits p + m * (4*p) ≤
        overhead β * (z*(bits z - bits m) + r*(bits r - bits m)) + overhead δ*m := by
  have mp : 0 < m := lt_of_lt_of_le (by positivity) rare
  have rp : 0 < r := by linarith only [sum,positive,rare]
  let p := β*z/m + δ
  have ppos : 0 < p := by unfold p; positivity
  have pm : p ≤ 1/2 := by
    have u : β*z/m ≤ 1/4 := (div_le_iff₀ mp).mpr
      (by linarith only [rare,mul_le_mul_of_nonneg_right tiny positive.le])
    unfold p
    linarith only [u,little]
  refine ⟨p,ppos,pm,?_⟩
  have small := half_gain positive rare
  have hr := bits_antitone rp (show r ≤ m by linarith only [sum,positive])
  have v : 0 ≤ r * (bits r - bits m) :=
    mul_nonneg rp.le (sub_nonneg.mpr hr)
  have prior := mul_le_mul_of_nonneg_left v
    (overhead_nonneg hb.le (by linarith only [tiny]))
  have ratio := bits_antitone (div_pos (mul_pos hb positive) mp)
    (show β*z/m ≤ p from le_add_of_nonneg_right hδ.le)
  rw [bits,bits,Real.log_div (mul_pos hb positive).ne' mp.ne',
    Real.log_mul hb.ne' positive.ne'] at ratio
  have cost : bits p ≤ bits β + (bits z - bits m) := by
    unfold bits
    rw [← sub_div,← add_div]
    convert ratio using 2
    ring
  have u := mul_le_mul_of_nonneg_left cost (mul_pos hb positive).le
  have w := mul_le_mul_of_nonneg_left small
    (mul_nonneg (mul_pos hb positive).le
      (add_nonneg (bits_nonneg hb.le (by linarith only [tiny])) (by norm_num : (0:ℝ) ≤ 4)))
  have e := bits_antitone hδ (show δ ≤ p from le_add_of_nonneg_left (by positivity))
  have f := mul_le_mul_of_nonneg_left e (mul_pos hδ rp).le
  have g := mul_le_mul_of_nonneg_right (show r ≤ m by linarith only [sum,positive])
    (mul_nonneg hδ.le (bits_nonneg hδ.le (by linarith only [little])))
  have pmul : m * (4*p) = 4*(β*z + δ*m) := by
    unfold p
    field_simp
  rw [pmul]
  unfold overhead at *
  linarith only [prior,u,w,f,g,mul_pos hδ mp]

end DistinctPressure.PacketGain.Probe
