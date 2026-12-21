import CutOverlaps.AnchorPrecision

/-! Take the suffix fraction small after the entropy allowance.
Then choose all four accuracy slopes. None of these constants
depends on the spelling length. -/

noncomputable section
open Filter Topology
namespace CutOverlaps.Anchor
open Signal

variable {ν χ D η l a b c w B K S : ℝ}

theorem choose (D B K : ℝ) (pos : 0 < ν) (speed : 0 < χ) (live : 0 < η) :
    ∃ l a b c w : ℝ, 0 < l ∧ l < 1 ∧ 0 < a ∧ a < χ ∧ χ < b ∧ b < c ∧
      0 < w ∧ c < w+a ∧ c < l*ν+a ∧
      (D+l)*c + l*B + l*B + K*w + K*w < D*χ+η := by
  let t (x : ℝ) := x*ν/4
  let f (x : ℝ) := (D+x)*(χ+2*t x) + x*B + x*B + K*(4*t x) + K*(4*t x)
  have price : ContinuousAt f 0 := by unfold f t; fun_prop
  have depth : ContinuousAt t 0 := by unfold t; fun_prop
  have first := price.tendsto.eventually (gt_mem_nhds (show f 0 < D*χ+η by
    simpa [f,t] using live))
  have second := depth.tendsto.eventually (gt_mem_nhds (show t 0 < χ by
    simpa [t] using speed))
  have third : ∀ᶠ x : ℝ in 𝓝 0, x < 1 := gt_mem_nhds zero_lt_one
  have good := ((first.and second).and third).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  obtain ⟨l,hl,⟨small,fit⟩,lt⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from
    self_mem_nhdsWithin).and good).exists
  have pt : 0 < t l := by unfold t; positivity
  refine ⟨l,χ-t l,χ+t l,χ+2*t l,4*t l,hl,lt,sub_pos.mpr fit,sub_lt_self _ pt,
    lt_add_of_pos_right _ pt,?_,by positivity,?_,?_,small⟩
  · linarith only [pt]
  · linarith only [pt]
  · unfold t at pt ⊢
    linarith only [pt]

theorem funds (hl : 0 < l) (hc : 0 < c) (hw : 0 < w)
    (nn : 0 ≤ D) (nonneg : 0 ≤ K) (price : 0 ≤ B)
    (room : (D+l)*c + l*B + l*B + K*w + K*w < S) :
    ∀ᶠ n : ℕ in atTop,
      (D+l)*linearLevel c n + (1+l*(n*B)) + linearLevel l n * B +
      K*((linearLevel w n:ℝ)+3) + K*((linearLevel w n:ℝ)+3) ≤ S*n := by
  filter_upwards [Signal.line room (D+l+1+B+8*K)] with n big
  linarith only [big,mul_le_mul_of_nonneg_left (Signal.upper hc.le n) (add_nonneg nn hl.le),
    mul_le_mul_of_nonneg_right (Signal.upper hl.le n) price,
    mul_le_mul_of_nonneg_left (Signal.upper hw.le n) nonneg]

theorem suffix_size (hl : l < 1) (nn : 0 ≤ l) :
    ∀ᶠ n : ℕ in atTop, linearLevel l n ≤ n := by
  filter_upwards [Signal.line hl 1] with n high
  apply Nat.cast_le (α := ℝ) |>.mp
  simpa only [one_mul] using (Signal.upper nn n).trans high

end CutOverlaps.Anchor
