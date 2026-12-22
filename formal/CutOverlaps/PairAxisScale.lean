import CutOverlaps.PairAxisAffine

/-! Rescale any finite family of signed real affine contractions
around the midpoint of [0,1]. One positive scale suffices for all
letters, including orientation-reversing ones. -/

noncomputable section
open Set
namespace CutOverlaps.Curve

theorem rescale {A : Type*} [Finite A] (a t : A → ℝ) (size : ∀ i, |a i| < 1) :
    ∃ s : ℝ, 0 < s ∧ ∀ i,
      MapsTo (fun x => a i*x + (s*t i + (1-a i)/2)) Line.segment Line.segment := by
  let δ := fun i => (1-|a i|)/2
  have pos (i : A) : 0 < δ i := half_pos (sub_pos.mpr (size i))
  obtain ⟨M,bound⟩ := (finite_range (fun i => |t i| / δ i)).bddAbove
  let B := max 1 M
  have big : 0 < B := lt_max_of_lt_left zero_lt_one
  have small (i : A) : |B⁻¹*t i| ≤ δ i := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr big),inv_mul_le_iff₀ big]
    exact (div_le_iff₀ (pos i)).mp ((bound (mem_range_self i)).trans (le_max_right _ _))
  refine ⟨B⁻¹,inv_pos.mpr big,?_⟩
  intro i x hx
  have middle : |x-1/2| ≤ 1/2 := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have radius : |a i*(x-1/2)+B⁻¹*t i| ≤ 1/2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (a i)]
    exact (add_le_add (mul_le_mul_of_nonneg_left middle (abs_nonneg _)) (small i)).trans_eq
      (by unfold δ; ring)
  obtain ⟨lo,hi⟩ := abs_le.mp radius
  exact ⟨by linarith only [lo],by linarith only [hi]⟩

end CutOverlaps.Curve